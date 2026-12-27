import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofA6463x179
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpd6f714caafr0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpd6f714caafr1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpd6f714caafr2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lpd6f714caafr3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lpd6f714caafr4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpd6f714caafr5:FQ.R:=.le (.v 1) (.k 21)
private noncomputable def lpd6f714caafr6:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lpd6f714caafr7:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpd6f714caafr8:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpd6f714caafr9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpd6f714caafr10:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lpd6f714caafr11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lpd6f714caafr12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpd6f714caafr13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpd6f714caafr14:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpd6f714caafr15:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpd6f714caafr16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lpd6f714caafr17:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lpd6f714caafr18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpd6f714caafr19:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpd6f714caafr20:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpd6f714caafr21:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpd6f714caafr22:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpd6f714caafr23:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpd6f714caafr24:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpd6f714caafr25:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd6f714caafr26:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpd6f714caafr27:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpd6f714caafr28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def lpd6f714caafr29:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpd6f714caafr30:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpd6f714caafr31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpd6f714caafr32:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd6f714caafr33:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lpd6f714caafr34:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpd6f714caafr35:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpd6f714caafr36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lpd6f714caafr37:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lpd6f714caafr38:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpd6f714caafr39:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lpd6f714caafr40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lpd6f714caafr41:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpd6f714caafr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr43:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lpd6f714caafr44:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lpd6f714caafr45:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7310845539) (.v 3))) (.mul (16287322383) (.sub (.v 4) (.v 5)))) (.mul (-23598151923) (.v 6))) (.mul (3527081509) (.v 7))) (.mul (818171517) (.v 8))) (.mul (1465103235) (.v 9))) (.mul (2226559285) (.v 10))) (.mul (1157808507) (.v 11))) (.mul (1539098281) (.v 12))) (.mul (343730452) (.v 13))) (.k 0)
private noncomputable def lpd6f714caafr46:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpd6f714caafr47:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def lpd6f714caafr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpd6f714caafr49:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpd6f714caafr50:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpd6f714caafr51:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpd6f714caafr52:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpd6f714caafr53:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr54:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def lpd6f714caafr55:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpd6f714caafr56:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd6f714caafr57:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpd6f714caafr58:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr59:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def lpd6f714caafr60:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def lpd6f714caafr61:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 14))
private noncomputable def lpd6f714caafr62:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpd6f714caafr63:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpd6f714caafr64:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd6f714caafr65:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpd6f714caafr66:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def lpd6f714caafr67:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def lpd6f714caafr68:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpd6f714caafr69:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpd6f714caafr70:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpd6f714caafr71:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpd6f714caafr72:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpd6f714caafr73:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 128))
private noncomputable def lpd6f714caafr74:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lpd6f714caafr75:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def lpd6f714caafr76:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpd6f714caafr77:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def lpd6f714caafr78:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpd6f714caafr79:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpd6f714caafr80:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpd6f714caafr81:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 14))
private noncomputable def lpd6f714caafr82:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpd6f714caafr83:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpd6f714caafr84:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpd6f714caafr85:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def lpd6f714caafr86:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpd6f714caafr87:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def lpd6f714caafr88:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 128))
private noncomputable def lpd6f714caafr89:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def lpd6f714caafr90:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpd6f714caafr91:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpd6f714caafr92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 128)
private noncomputable def lpd6f714caafr93:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 8) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd6f714caafr94:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 15)))
private noncomputable def lpd6f714caafr95:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpd6f714caafr96:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpd6f714caafr97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 128)
private noncomputable def lpd6f714caafr98:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 14))) (.mul (2) (.v 15))
private noncomputable def lpd6f714caafr99:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr100:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpd6f714caafr101:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def lpd6f714caafr102:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd6f714caafr103:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lpd6f714caafr104:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def lpd6f714caafr105:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd6f714caafr106:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def lpd6f714caafr107:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def lpd6f714caafr108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 15)))))
private noncomputable def lpd6f714caafr109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 15)))))
private noncomputable def lpd6f714caafr110:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd6f714caafr111:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 15))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd6f714caafr112:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 15))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd6f714caafr113:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 14))))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd6f714caafr115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 15))))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr116:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def lpd6f714caafr117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 14)))))
private noncomputable def lpd6f714caafr118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 14)))))
private noncomputable def lpd6f714caafr119:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 15)))))
private noncomputable def lpd6f714caafr120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd6f714caafr121:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 14))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd6f714caafr122:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 15))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd6f714caafr123:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 14))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr125:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 15))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr126:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpd6f714caafr127:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 15))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd6f714caafr128:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpd6f714caafr129:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpd6f714caafr130:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 14))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd6f714caafr131:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 14))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr132:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 15))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr133:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpd6f714caafr134:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 8) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd6f714caafr135:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 8)
private noncomputable def lpd6f714caafr136:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 14)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpd6f714caafr137:FQ.R:=.le (.sub (.mul (2) (.v 15)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lpd6f714caafr138:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 8) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def lpd6f714caafr139:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def lpd6f714caafr140:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 14))) (.k 1)) (.v 3)
private noncomputable def lpd6f714caafr141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 14))) (.v 15)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpd6f714caafr142:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpd6f714caafr143:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpd6f714caafr144:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def lpd6f714caafr145:FQ.R:=.le (.v 4) (.k 33)
private noncomputable def lpd6f714caafr146:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def lpd6f714caafr147:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (7310845539) (.v 3))) (.mul (16287322383) (.sub (.v 4) (.v 5)))) (.mul (-23598151923) (.v 6))) (.mul (3527081509) (.v 7))) (.mul (30000005000) (.v 6))) (.mul (818171517) (.v 8))) (.mul (1465103235) (.v 9))) (.mul (-14404479650) (.v 10))) (.mul (2226559285) (.v 11))) (.mul (1157808507) (.v 12))) (.mul (1539098281) (.v 13))) (.mul (343730452) (.v 14))) (.k 0)
private noncomputable def lpd6f714caafr148:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lpd6f714caafr149:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 7)
private noncomputable def lpd6f714caafr150:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpd6f714caafr151:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def lpd6f714caafr152:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lpd6f714caafr153:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 15))
private noncomputable def lpd6f714caafr154:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def lpd6f714caafr155:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr156:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lpd6f714caafr157:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lpd6f714caafr158:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (2) (.k 128))
private noncomputable def lpd6f714caafr159:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd6f714caafr160:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def lpd6f714caafr161:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpd6f714caafr162:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def lpd6f714caafr163:FQ.R:=.le (.mul (4) (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr164:FQ.R:=.le (.mul (3) (.k 128)) (.v 13)
private noncomputable def lpd6f714caafr165:FQ.R:=.le (.mul (15) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr166:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (5) (.k 128))
private noncomputable def lpd6f714caafr167:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr168:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lpd6f714caafr169:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lpd6f714caafr170:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpd6f714caafr171:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 14)))
private noncomputable def lpd6f714caafr172:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpd6f714caafr173:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpd6f714caafr174:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def lpd6f714caafr175:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpd6f714caafr176:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def lpd6f714caafr177:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def lpd6f714caafr178:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def lpd6f714caafr179:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 128)
private noncomputable def lpd6f714caafr180:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def lpd6f714caafr181:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpd6f714caafr182:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def lpd6f714caafr183:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def lpd6f714caafr184:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lpd6f714caafr185:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lpd6f714caafr186:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpd6f714caafr187:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lpd6f714caafr188:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr189:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr190:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lpd6f714caafr191:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lpd6f714caafr192:FQ.R:=.le (.mul (7) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr193:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr194:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 13)
private noncomputable def lpd6f714caafr195:FQ.R:=.le (.mul (2) (.k 128)) (.v 10)
private noncomputable def lpd6f714caafr196:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lpd6f714caafr197:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 10)) (.k 128))
private noncomputable def lpd6f714caafr198:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def lpd6f714caafr199:FQ.R:=.le (.mul (4) (.v 10)) (.v 16)
private noncomputable def lpd6f714caafr200:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def lpd6f714caafr201:FQ.R:=.eq (.v 10) (.mul (3) (.k 128))
private noncomputable def lpd6f714caafr202:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 7))
private noncomputable def lpd6f714caafr203:FQ.R:=.le (.mul (4) (.k 128)) (.v 7)
private noncomputable def lpd6f714caafr204:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def lpd6f714caafr205:FQ.R:=.eq (.v 16) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lpd6f714caafr206:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (2) (.k 128))
private noncomputable def lpd6f714caafr207:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (3) (.k 128))
private noncomputable def lpd6f714caafr208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (4) (.k 128))
private noncomputable def lpd6f714caafr209:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr210:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpd6f714caafr211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (5) (.k 128))
private noncomputable def lpd6f714caafr212:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lpd6f714caafr213:FQ.R:=.eq (.v 15) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def lpd6f714caafr214:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpd6f714caafr215:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpd6f714caafr216:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lpd6f714caafr217:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpd6f714caafr218:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpd6f714caafr219:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpd6f714caafr220:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpd6f714caafr221:FQ.R:=.le (.v 15) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd6f714caafr222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (6) (.k 128))
private noncomputable def lpd6f714caafr223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 8)
private noncomputable def lpd6f714caafr224:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpd6f714caafr225:FQ.R:=.le (.v 16) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd6f714caafr226:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (6) (.k 128))
private noncomputable def lpd6f714caafr227:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lpd6f714caafr228:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 8)
private noncomputable def lpd6f714caafr229:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def lpd6f714caafr230:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpd6f714caafr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr232:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd6f714caafr233:FQ.R:=.le (.mul (5) (.v 16)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpd6f714caafr234:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpd6f714caafr235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpd6f714caafr236:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpd6f714caafr237:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 8)
private noncomputable def lpd6f714caafr238:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def lpd6f714caafr239:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpd6f714caafr240:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpd6f714caafr241:FQ.R:=.eq (.v 10) (.mul (2) (.k 128))
private noncomputable def lpd6f714caafr242:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def lpd6f714caafr243:FQ.R:=.le (.mul (4) (.k 128)) (.v 10)
private noncomputable def lpd6f714caafr244:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def lpd6f714caafr245:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lpd6f714caafr246:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def lpd6f714caafr247:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lpd6f714caafr248:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lpd6f714caafr249:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def lpd6f714caafr250:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 13)
private noncomputable def lpd6f714caafr251:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (2) (.v 17))) (.v 14)
@[reducible] private noncomputable def lpd6f714caafc0:List FQ.C:=[⟨[lpd6f714caafr0,lpd6f714caafr1],[1,1]⟩,⟨[lpd6f714caafr1,lpd6f714caafr0],[1,1]⟩,⟨[lpd6f714caafr2,lpd6f714caafr3],[1,1]⟩]
private theorem lpd6f714caafk0:FQ.allOk 1 lpd6f714caafc0=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc1:List FQ.C:=[⟨[lpd6f714caafr4,lpd6f714caafr5,lpd6f714caafr6],[1,1,1]⟩,⟨[lpd6f714caafr1,lpd6f714caafr7,lpd6f714caafr8],[1,2,1]⟩,⟨[lpd6f714caafr9,lpd6f714caafr10,lpd6f714caafr11],[2,1,1]⟩]
private theorem lpd6f714caafk1:FQ.allOk 2 lpd6f714caafc1=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc2:List FQ.C:=[⟨[lpd6f714caafr12,lpd6f714caafr13],[1,1]⟩]
private theorem lpd6f714caafk2:FQ.allOk 3 lpd6f714caafc2=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc3:List FQ.C:=[⟨[lpd6f714caafr4,lpd6f714caafr14,lpd6f714caafr15,lpd6f714caafr16,lpd6f714caafr17],[4,4,4,1,4]⟩,⟨[lpd6f714caafr9,lpd6f714caafr18,lpd6f714caafr19,lpd6f714caafr20,lpd6f714caafr21,lpd6f714caafr22],[2,1,1,1,-3,1]⟩]
private theorem lpd6f714caafk3:FQ.allOk 6 lpd6f714caafc3=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc4:List FQ.C:=[⟨[lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr23,lpd6f714caafr24,lpd6f714caafr25,lpd6f714caafr26,lpd6f714caafr27,lpd6f714caafr28,lpd6f714caafr29],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpd6f714caafr4,lpd6f714caafr30,lpd6f714caafr31,lpd6f714caafr24,lpd6f714caafr32,lpd6f714caafr33,lpd6f714caafr34,lpd6f714caafr35,lpd6f714caafr36],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd6f714caafr4,lpd6f714caafr30,lpd6f714caafr31,lpd6f714caafr24,lpd6f714caafr32,lpd6f714caafr33,lpd6f714caafr34,lpd6f714caafr35,lpd6f714caafr37],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpd6f714caafk4:FQ.allOk 8 lpd6f714caafc4=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc5:List FQ.C:=[⟨[lpd6f714caafr9,lpd6f714caafr18,lpd6f714caafr23,lpd6f714caafr38,lpd6f714caafr39,lpd6f714caafr40,lpd6f714caafr41,lpd6f714caafr42,lpd6f714caafr43,lpd6f714caafr44],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpd6f714caafk5:FQ.allOk 9 lpd6f714caafc5=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc6:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr51,lpd6f714caafr52,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr56,lpd6f714caafr57],[1,3527081509,1157808507,7310829540,22689157461,2226559285,818171517,6046270374,7310845539,1539098281,343730452,29999997000,16287322383,1465103235]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr50,lpd6f714caafr51,lpd6f714caafr52,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr56,lpd6f714caafr57],[1,3527081509,1157808507,1539098281,7310829540,22689157461,818171517,6046270374,7310845539,2226559285,343730452,29999997000,16287322383,1465103235]⟩]
private theorem lpd6f714caafk6:FQ.allOk 14 lpd6f714caafc6=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc7:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr64,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr67,lpd6f714caafr68,lpd6f714caafr69,lpd6f714caafr70],[2,7054163018,28181976078,15999,15999,4453118570,1636343034,2930206470,15378337920,17196338844,15378321921,14621643081,-14621659080,2315617014,3078196562,687460904]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr64,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr67,lpd6f714caafr68,lpd6f714caafr69,lpd6f714caafr59,lpd6f714caafr60],[2,7054163018,28181976078,15999,15999,1636343034,2930206470,15378337920,17196338844,15378321921,14621643081,-14621659080,2315617014,3078196562,4453118570,687460904]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr4,lpd6f714caafr71,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr56,lpd6f714caafr75],[2,7054163018,2315617014,59999974002,31998,4453118570,1636343034,16287322383,-3655414770,3078196562,687460904,59999994000,13357115913,47196303846,14621659080]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr77],[4,14108326036,4631234028,72803612160,90374350908,47196335844,47196335844,8906237140,3272686068,32574644766,21588995532,16287322383,6156393124,1374921808,26714231826,112345625376]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr78,lpd6f714caafr56,lpd6f714caafr79],[4,14108326036,4631234028,19495524108,90756629844,9747794052,9747794052,8906237140,3272686068,-2436948513,6156393124,1374921808,81008811792,53428463652,74897083584,5860412940]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr80,lpd6f714caafr81,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr83],[4,14108326036,4631234028,120000012000,8906237140,3272686068,5860412940,16287322383,6156393124,1374921808,119999988000,47196335844,65149289532,94392607692,112345625376]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr84,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr80,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr85],[4,14108326036,4631234028,90756629844,8906237140,3272686068,5860412940,29243382156,16287322383,6156393124,1374921808,-3636065844,65149289532,94392607692,65149289532]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr71,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr56,lpd6f714caafr75],[2,7054163018,2315617014,3078196562,59999974002,31998,1636343034,16287322383,-3655414770,4453118570,687460904,59999994000,13357115913,47196303846,14621659080]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr74,lpd6f714caafr77],[4,14108326036,4631234028,6156393124,72803612160,90374350908,47196335844,47196335844,3272686068,32574644766,21588995532,16287322383,8906237140,1374921808,26714231826,112345625376]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr50,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr78,lpd6f714caafr56,lpd6f714caafr79],[4,14108326036,4631234028,6156393124,19495524108,90756629844,9747794052,9747794052,3272686068,-2436948513,8906237140,1374921808,81008811792,53428463652,74897083584,5860412940]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr80,lpd6f714caafr81,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr83],[4,14108326036,4631234028,6156393124,120000012000,3272686068,5860412940,16287322383,8906237140,1374921808,119999988000,47196335844,65149289532,94392607692,112345625376]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr84,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr80,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr85],[4,14108326036,4631234028,6156393124,90756629844,3272686068,5860412940,29243382156,16287322383,8906237140,1374921808,-3636065844,65149289532,94392607692,65149289532]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr52,lpd6f714caafr76,lpd6f714caafr84,lpd6f714caafr87,lpd6f714caafr88,lpd6f714caafr89],[4,14108326036,4631234028,6156393124,119999948004,8906237140,3272686068,5860412940,24659181100,28769282552,94392607692,474099604,65149289532,16287322383,1374921808]⟩]
private theorem lpd6f714caafk7:FQ.allOk 15 lpd6f714caafc7=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc8:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr65,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr93,lpd6f714caafr94],[2,7054163018,2315617014,3078196562,2315899494,1635613612,4453118570,39166836588,2854098513,76107957,28257851030,16211214426,-20947037489,687460904,545447678,47348551758]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr98,lpd6f714caafr99,lpd6f714caafr100],[4,14108326036,4631234028,6156393124,30516433410,80727803184,48467386248,8906237140,32574644766,116727325932,-23674275879,1374921808,26714231826,5348319132,1636343034,27060068604]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr102,lpd6f714caafr103],[4,14108326036,4631234028,6156393124,114544076376,129181148316,27060068604,8906237140,16363430340,32574644766,127423964196,-23674275879,1374921808,26714231826,1636343034,304431828]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr49,lpd6f714caafr104,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr105,lpd6f714caafr106],[4,14108326036,4631234028,6156393124,43727994768,74636380516,8906237140,2727238390,32574644766,43423498944,78333673176,-15492560709,1374921808,26714231826,272723839,48785859192]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr108,lpd6f714caafr109],[20,70541630180,23156170140,30781965620,73488386640,44531185700,217117494720,29302064700,269078526900,297412487280,2587482720,36663045420,-118371379395,6874609040,6765017151,1416698019]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr98,lpd6f714caafr110],[4,14108326036,4631234028,6156393124,65758217184,63727426956,27060068604,7877283342,8906237140,32574644766,78333673176,-23674275879,1374921808,26714231826,24545145510,1636343034]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr111],[4,14108326036,4631234028,6156393124,22122402944,31000566276,27060068604,32422428852,8906237140,10908953560,32574644766,61970242836,-23674275879,1374921808,26714231826,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr112],[8,28216652072,9262468056,12312786248,66062713008,105636946792,54120137208,64844857704,17812474280,10908953560,65149289532,145758392792,-47348551758,2749843616,53428463652,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr113,lpd6f714caafr114,lpd6f714caafr100],[20,70541630180,23156170140,30781965620,407107568145,323414228940,269078526900,44531185700,162873223830,530153438340,-118371379395,6874609040,133571159130,1337079783,6844635387,108558747360]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr115,lpd6f714caafr102],[40,141083260360,46312340280,61563931240,1408050114315,1279634210040,89062371400,165156462540,325746447660,269078526900,1268151005400,-236742758790,13749218080,267142318260,76107957,16287322383]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr113,lpd6f714caafr110],[4,14108326036,4631234028,6156393124,23273706843,14637135936,48785859192,8906237140,32574644766,10696638264,61970242836,-23674275879,1374921808,26714231826,818171517,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr111],[4,14108326036,4631234028,6156393124,49182471548,31000566276,32422428852,8906237140,10908953560,32574644766,27060068604,61970242836,-23674275879,1374921808,26714231826,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr112],[8,28216652072,9262468056,12312786248,120182850216,105636946792,64844857704,17812474280,10908953560,65149289532,54120137208,145758392792,-47348551758,2749843616,53428463652,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr65,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr117,lpd6f714caafr118,lpd6f714caafr100],[20,70541630180,23156170140,30781965620,73488386640,105971264640,44531185700,29302064700,274253492340,299999970000,256368022860,-118371379395,6874609040,1337079783,6844635387,108558747360]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr119,lpd6f714caafr102],[40,141083260360,46312340280,61563931240,770135708220,89062371400,165156462540,325746447660,269078526900,628333900380,639817105020,-236742758790,13749218080,267142318260,76107957,16287322383]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr109],[4,14108326036,4631234028,6156393124,1167643026,27060068604,8906237140,16363430340,5708197026,152215914,32422428852,14047530846,47922711990,-23674275879,1374921808,1636343034]⟩]
private theorem lpd6f714caafk8:FQ.allOk 16 lpd6f714caafc8=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc9:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr117,lpd6f714caafr110],[4,14108326036,4631234028,6156393124,25712788536,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr111],[4,14108326036,4631234028,6156393124,6622119806,27060068604,8906237140,10908953560,5708197026,152215914,32422428852,14047530846,47922711990,-23674275879,1374921808,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr113,lpd6f714caafr120],[4,14108326036,4631234028,6156393124,5258500611,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr113,lpd6f714caafr121,lpd6f714caafr100],[260,917041192340,301030211820,400165553060,623467627650,4299732614280,578905414100,1276351181490,841000728300,3058998881700,-1538827932135,89369917520,895424340390,24226672566,13689270774,1274371007940]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr113,lpd6f714caafr110],[4,14108326036,4631234028,6156393124,5258500611,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr122],[8,28216652072,9262468056,12312786248,120182850216,105636946792,64844857704,17812474280,10908953560,65149289532,54120137208,145758392792,-47348551758,2749843616,53428463652,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr31,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr65,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr98,lpd6f714caafr123],[4,14108326036,4631234028,6156393124,25361728440,8906237140,24697361424,27060068604,7877283342,51273540576,27060132600,-23674275879,1374921808,18836948484,24545145510,1636343034]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr124,lpd6f714caafr114,lpd6f714caafr100],[40,141083260360,46312340280,61563931240,927866917845,727053244860,538157053800,89062371400,325746447660,1113790068000,-236742758790,13749218080,267142318260,1337079783,15026350557,257229888210]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr125,lpd6f714caafr102],[20,70541630180,23156170140,30781965620,561684728115,628400911470,134539263450,44531185700,87144708690,162873223830,627986866140,-118371379395,6874609040,133571159130,76107957,8105607213]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr126,lpd6f714caafr72,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr108,lpd6f714caafr109],[20,70541630180,23156170140,30781965620,70900903920,44531185700,217117494720,226511583360,162873223830,39250528140,-118371379395,6874609040,133571159130,599999940000,6765017151,1416698019]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr124,lpd6f714caafr110],[44,155191586396,50943574308,67720324364,453343788414,553730823456,248570463624,356646717372,97968608540,358321092426,812580113916,-260417034669,15124139888,293856550086,4909029102,13090744272]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr117,lpd6f714caafr118,lpd6f714caafr100],[20,70541630180,23156170140,30781965620,405971234640,44531185700,162873223830,226511583360,29856439500,-118371379395,6874609040,133571159130,146976773280,1337079783,6844635387,108558747360]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr119,lpd6f714caafr102],[40,141083260360,46312340280,61563931240,269078526900,89062371400,165156462540,325746447660,127276719060,1140874286340,-236742758790,13749218080,267142318260,1002114362640,76107957,16287322383]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr108,lpd6f714caafr109],[20,70541630180,23156170140,30781965620,234992135540,44531185700,154697142980,162873223830,62420351740,164091231620,-118371379395,6874609040,133571159130,209397125020,3643999564,4537715606]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr124,lpd6f714caafr55,lpd6f714caafr110],[44,155191586396,50943574308,67720324364,356646717372,97968608540,358321092426,248570463624,110665861878,701914252038,-260417034669,15124139888,293856550086,4909029102,850097680620,13090744272]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr111],[4,14108326036,4631234028,6156393124,32422428852,8906237140,10908953560,32574644766,27060068604,12787771288,49182471548,-23674275879,1374921808,26714231826,67364376820,272723839]⟩]
private theorem lpd6f714caafk9:FQ.allOk 16 lpd6f714caafc9=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc10:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr112],[8,28216652072,9262468056,12312786248,64844857704,17812474280,10908953560,65149289532,54120137208,25575542576,120182850216,-47348551758,2749843616,53428463652,134728753640,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr124,lpd6f714caafr55,lpd6f714caafr120],[44,155191586396,50943574308,67720324364,356646717372,97968608540,358321092426,248570463624,110665861878,701914252038,-260417034669,15124139888,293856550086,4909029102,850097680620,13090744272]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr124,lpd6f714caafr55,lpd6f714caafr121,lpd6f714caafr100],[500,1763540754500,578904253500,769549140500,140744173350,10333287306180,1113279642500,4071830595750,5808146549220,-2959284484875,171865226000,3339278978250,24226672566,3383705401560,30052701114,3140241849840]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr127,lpd6f714caafr102],[40,141083260360,46312340280,61563931240,1139859513580,1282678528320,270600686040,89062371400,163126917020,325746447660,1268151005400,-236742758790,13749218080,267142318260,25369319,16211214426]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr109],[4,14108326036,4631234028,6156393124,32422428852,8906237140,16363430340,32574644766,27060068604,18242248068,43727994768,-23674275879,1374921808,26714231826,56455423260,1636343034]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr101,lpd6f714caafr107,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr122],[8,28216652072,9262468056,12312786248,64844857704,17812474280,10908953560,65149289532,54120137208,25575542576,120182850216,-47348551758,2749843616,53428463652,134728753640,272723839]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr124,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129,lpd6f714caafr114],[40,141083260360,46312340280,61563931240,742526712000,89062371400,58604129400,-236742758790,13749218080,10618663683,1314895213140,906940761210,651492895320,603594425655,2023210477800,5744766657]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr124,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129,lpd6f714caafr118],[80,282166520720,92624680560,123127862480,1025472091440,178124742800,117208258800,-473485517580,27498436160,15492560709,2399999760000,1411747856430,1302985790640,1293360351165,3471944289900,17234299971]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr124,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129,lpd6f714caafr120],[40,141083260360,46312340280,61563931240,512736045720,89062371400,58604129400,-236742758790,13749218080,10618663683,1199999880000,677150094930,651492895320,603594425655,1678524478380,5744766657]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr124,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129,lpd6f714caafr121],[160,564333041440,185249361120,246255724960,1936048849740,356249485600,234416517600,-946971035160,54996872320,30985121418,4799999520000,2708600379720,2605971581280,2471825369190,6714097913520,5744766657]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr124,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129,lpd6f714caafr130],[1040,3668164769360,1204120847280,1600662212240,13331137188720,2315621656400,1523707364400,-6155311728540,357479670080,218637589188,31199996880000,18180379133880,16938815278320,16555170065580,44790589769280,17234299971]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr114,lpd6f714caafr100],[20,70541630180,23156170140,30781965620,444991495330,350155824600,286906257340,44531185700,162873223830,547981168780,-118371379395,6874609040,133571159130,891386522,7290328648,135300343020]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr132,lpd6f714caafr102],[20,70541630180,23156170140,30781965620,563206887255,632206309320,135300343020,44531185700,86383629120,162873223830,629509025280,-118371379395,6874609040,133571159130,76107957,8105607213]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr55,lpd6f714caafr108,lpd6f714caafr109],[40,141083260360,46312340280,61563931240,187261055220,407563919340,89062371400,246973934220,325746447660,453023166720,-236742758790,13749218080,267142318260,106692491340,4166981541,12196448799]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr110],[20,70541630180,23156170140,30781965620,218337931125,318637134780,135300343020,162112144260,44531185700,162873223830,391668365880,-118371379395,6874609040,133571159130,2454514551,5727200619]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr55,lpd6f714caafr118,lpd6f714caafr100],[20,70541630180,23156170140,30781965620,432712830300,44531185700,162873223830,248796246410,7571776450,-118371379395,6874609040,133571159130,891386522,102407447180,7290328648,135300343020]⟩]
private theorem lpd6f714caafk10:FQ.allOk 16 lpd6f714caafc10=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc11:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr49,lpd6f714caafr91,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr119,lpd6f714caafr102],[40,141083260360,46312340280,61563931240,1140874286340,1279634210040,269078526900,89062371400,165156462540,325746447660,1268151005400,-236742758790,13749218080,267142318260,76107957,16287322383]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr55,lpd6f714caafr110],[20,70541630180,23156170140,30781965620,162112144260,44531185700,162873223830,135300343020,38030091735,353638274145,-118371379395,6874609040,133571159130,2454514551,388639413510,5727200619]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr66,lpd6f714caafr116,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr55,lpd6f714caafr120],[20,70541630180,23156170140,30781965620,162112144260,44531185700,162873223830,135300343020,38030091735,353638274145,-118371379395,6874609040,133571159130,2454514551,388639413510,5727200619]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr96,lpd6f714caafr49,lpd6f714caafr126,lpd6f714caafr72,lpd6f714caafr66,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr131,lpd6f714caafr55,lpd6f714caafr121,lpd6f714caafr100],[380,1340290973420,439967232660,584857346780,8183149312050,846092528300,38394463650,3094591252770,4433572715460,-2249056208505,130617571760,2537852023470,24226672566,2532853429080,21870985944,2570706517380]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr18,lpd6f714caafr133,lpd6f714caafr49,lpd6f714caafr62,lpd6f714caafr97,lpd6f714caafr54,lpd6f714caafr134,lpd6f714caafr131,lpd6f714caafr80,lpd6f714caafr128,lpd6f714caafr78,lpd6f714caafr82,lpd6f714caafr129],[80,282166520720,92624680560,123127862480,844420395420,844420395420,178124742800,117208258800,-443310234910,27498436160,6035056534,23674275879,2399999760000,1566673463520,1302985790640,1739305491775,3781795504080]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr83,lpd6f714caafr49,lpd6f714caafr135,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr54,lpd6f714caafr136],[4,14108326036,4631234028,6156393124,78830190159,212730080481,4550670795,3367764909,9133099008,8906237140,1807582833,25249128591,138840570252,-25577043555,1374921808,1465103235]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr83,lpd6f714caafr72,lpd6f714caafr101,lpd6f714caafr137,lpd6f714caafr92,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr74,lpd6f714caafr93],[4,14108326036,4631234028,6156393124,5454540776,144935715000,76150359624,16211214426,32574644766,94392671688,152215914,-18219799099,8906237140,1374921808,26714231826,1090895356]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr83,lpd6f714caafr135,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr92,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr136],[4,14108326036,4631234028,6156393124,78830190159,212730080481,4550670795,3367764909,9133099008,1807582833,25249128591,138840570252,-25577043555,8906237140,1374921808,1465103235]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr90,lpd6f714caafr96,lpd6f714caafr83,lpd6f714caafr49,lpd6f714caafr135,lpd6f714caafr138,lpd6f714caafr65,lpd6f714caafr101,lpd6f714caafr139,lpd6f714caafr60],[8,28216652072,9262468056,12312786248,33126605343,335600495882,141937368230,12595942758,5080268901,17812474280,5080268901,488367745,68079496002,148752055824,29665906330,2749843616]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr104,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98],[2,7054163018,2315617014,22211868306,6843384442,10873821484,10873821484,4453118570,1636343034,16287322383,23348092506,18187606237,3078196562,687460904,13357115913,78715217330,40175780182]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr113],[2,7054163018,2315617014,43105446261,2833396038,7601135416,7601135416,4453118570,16287322383,18187606237,3078196562,687460904,29595452336,13357115913,104896705874,40175780182,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr124],[4,14108326036,4631234028,75514254258,20656747612,20656747612,8906237140,32574644766,10696638264,45920546839,6156393124,1374921808,26676359288,26714231826,237065795648,53079176464,1636343034]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr131],[2,7054163018,2315617014,29575411959,5752489086,13055612196,13055612196,4453118570,16287322383,13530034302,23642083017,3078196562,687460904,13357115913,115805659434,29266826622,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr52,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr141,lpd6f714caafr142,lpd6f714caafr143,lpd6f714caafr144,lpd6f714caafr145],[1,3527081509,1157808507,19507294338,12871099257,2226559285,56401136559,4090857585,1539098281,343730452,29999997000,818171517,48295529346,4090857585,1807582833,76107957]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr52,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr55,lpd6f714caafr141,lpd6f714caafr142,lpd6f714caafr143,lpd6f714caafr146],[4,14108326036,4631234028,87067091517,73175391024,8906237140,1807582833,117149576256,7325516175,6156393124,1374921808,119999988000,1465103235,66651319074,7325516175,35847224832]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr104,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98],[2,7054163018,2315617014,3078196562,22211868306,6843384442,10873821484,10873821484,1636343034,16287322383,23348092506,18187606237,4453118570,687460904,13357115913,78715217330,40175780182]⟩]
private theorem lpd6f714caafk11:FQ.allOk 16 lpd6f714caafc11=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc12:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr72,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr113],[2,7054163018,2315617014,3078196562,43105446261,2833396038,7601135416,7601135416,16287322383,18187606237,4453118570,687460904,29595452336,13357115913,104896705874,40175780182,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr124],[4,14108326036,4631234028,6156393124,75514254258,20656747612,20656747612,32574644766,10696638264,45920546839,8906237140,1374921808,26676359288,26714231826,237065795648,53079176464,1636343034]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr72,lpd6f714caafr76,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr74,lpd6f714caafr140,lpd6f714caafr98,lpd6f714caafr131],[2,7054163018,2315617014,3078196562,29575411959,5752489086,13055612196,13055612196,16287322383,13530034302,23642083017,4453118570,687460904,13357115913,115805659434,29266826622,818171517]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr52,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr141,lpd6f714caafr142,lpd6f714caafr143,lpd6f714caafr144,lpd6f714caafr145],[1,3527081509,1157808507,1539098281,19507294338,12871099257,56401136559,4090857585,2226559285,343730452,29999997000,818171517,48295529346,4090857585,1807582833,76107957]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr50,lpd6f714caafr52,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr55,lpd6f714caafr141,lpd6f714caafr142,lpd6f714caafr143,lpd6f714caafr146],[4,14108326036,4631234028,6156393124,87067091517,73175391024,1807582833,117149576256,7325516175,8906237140,1374921808,119999988000,1465103235,66651319074,7325516175,35847224832]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr4,lpd6f714caafr71,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr86,lpd6f714caafr149,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr151,lpd6f714caafr152],[1,1157808507,1539098281,12803688155,7310845539,2226559285,818171517,1465103235,7310821540,23598143923,3527081509,21697246625,6401853077,343730452,16287322383]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr149,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr154,lpd6f714caafr155,lpd6f714caafr152],[4,4631234028,6156393124,41466958568,9747794052,9747794052,8906237140,3272686068,986467916,4873945024,55401399484,14108326036,106284574604,25607412308,2436948513,1374921808,74897083584]⟩,⟨[lpd6f714caafr147,lpd6f714caafr148,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr149,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr156,lpd6f714caafr157,lpd6f714caafr158,lpd6f714caafr69,lpd6f714caafr155],[4,6156393124,118336977984,9747794052,9747794052,8906237140,3272686068,5860412940,53428463652,14108326036,29414555188,27580348140,72924147752,1972935832,-2436948513,4631234028,1374921808]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr159,lpd6f714caafr160,lpd6f714caafr161,lpd6f714caafr162,lpd6f714caafr163,lpd6f714caafr164,lpd6f714caafr165],[1,3527081509,6401853077,14090988039,2436948513,2436948513,2226559285,818171517,1465103235,909016461,8598169422,-2436948513,10126101474,14404479650,1157808507,1539098281,343730452]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr150,lpd6f714caafr162,lpd6f714caafr166,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr168,lpd6f714caafr78,lpd6f714caafr169],[12,42324978108,13893702084,299251970156,145607424308,145607424308,26718711420,9818058204,17581238820,76822236924,172853755800,-36401856077,18469179372,4124765424,341055292904,195447868596,349092126456]⟩]
private theorem lpd6f714caafk12:FQ.allOk 16 lpd6f714caafc12=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc13:List FQ.C:=[⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr49,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr170,lpd6f714caafr73,lpd6f714caafr53,lpd6f714caafr54,lpd6f714caafr74,lpd6f714caafr56,lpd6f714caafr171,lpd6f714caafr172,lpd6f714caafr77],[2,7054163018,2315617014,20000014000,20000002000,20000002000,4453118570,1636343034,16287322383,39999972002,-3655414770,3078196562,687460904,13357115913,47196303846,39999972002,39999972002,85378286924]⟩,⟨[lpd6f714caafr45,lpd6f714caafr46,lpd6f714caafr47,lpd6f714caafr58,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr61,lpd6f714caafr50,lpd6f714caafr72,lpd6f714caafr170,lpd6f714caafr73,lpd6f714caafr59,lpd6f714caafr60,lpd6f714caafr74,lpd6f714caafr56,lpd6f714caafr171,lpd6f714caafr172,lpd6f714caafr77],[2,7054163018,2315617014,3078196562,20000014000,20000002000,20000002000,1636343034,16287322383,39999972002,-3655414770,4453118570,687460904,13357115913,47196303846,39999972002,39999972002,85378286924]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr149,lpd6f714caafr59,lpd6f714caafr176,lpd6f714caafr177,lpd6f714caafr178],[20,23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,70541630180,231834538684,25263799227,6874609040,224691250752]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr149,lpd6f714caafr59,lpd6f714caafr179,lpd6f714caafr155,lpd6f714caafr178],[20,23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,70541630180,231834538684,25263799227,6874609040,224691250752]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr48,lpd6f714caafr4,lpd6f714caafr68,lpd6f714caafr62,lpd6f714caafr180,lpd6f714caafr86,lpd6f714caafr181,lpd6f714caafr149,lpd6f714caafr150,lpd6f714caafr156,lpd6f714caafr157,lpd6f714caafr182,lpd6f714caafr183,lpd6f714caafr155],[4,4631234028,6156393124,23967019532,79942814496,8906237140,5860412940,3272686068,55331231328,3272686068,14108326036,61396070604,43509592564,8548952696,68515614972,13856217675,1374921808]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr160,lpd6f714caafr69,lpd6f714caafr184,lpd6f714caafr185,lpd6f714caafr167,lpd6f714caafr186],[1,3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,1157808507,1539098281,9362135448,343730452,9362135448]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr160,lpd6f714caafr187,lpd6f714caafr188,lpd6f714caafr70,lpd6f714caafr189,lpd6f714caafr186],[1,3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,9362135448,1157808507,1539098281,343730452,9362135448]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr160,lpd6f714caafr190,lpd6f714caafr188,lpd6f714caafr191,lpd6f714caafr192,lpd6f714caafr186],[1,3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,9362135448,1157808507,1539098281,343730452,9362135448]⟩,⟨[lpd6f714caafr147,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr86,lpd6f714caafr149,lpd6f714caafr150,lpd6f714caafr160,lpd6f714caafr193,lpd6f714caafr194,lpd6f714caafr195,lpd6f714caafr196,lpd6f714caafr186,lpd6f714caafr197],[1,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,3527081509,6401853077,-2436948513,1157808507,1539098281,2660072627,343730452,9362135448,5977767756]⟩,⟨[lpd6f714caafr147,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr159,lpd6f714caafr160,lpd6f714caafr161,lpd6f714caafr194,lpd6f714caafr195,lpd6f714caafr196,lpd6f714caafr198,lpd6f714caafr199,lpd6f714caafr200],[1,6401853077,14090988039,2436948513,2436948513,2226559285,818171517,1465103235,909016461,8598169422,-2436948513,10126101474,1539098281,2660072627,343730452,1157808507,2226559185,-3527081509]⟩,⟨[lpd6f714caafr147,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr159,lpd6f714caafr160,lpd6f714caafr161,lpd6f714caafr194,lpd6f714caafr196,lpd6f714caafr198,lpd6f714caafr199,lpd6f714caafr201,lpd6f714caafr202],[3,19205559231,42272964117,7310845539,7310845539,6679677855,2454514551,4395309705,2727049383,25794508266,-7310845539,30378304422,4617294843,1031191356,3473425521,6679677555,-4453136372,3527081509]⟩,⟨[lpd6f714caafr147,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr72,lpd6f714caafr159,lpd6f714caafr149,lpd6f714caafr150,lpd6f714caafr160,lpd6f714caafr161,lpd6f714caafr194,lpd6f714caafr196,lpd6f714caafr186,lpd6f714caafr198,lpd6f714caafr203],[2,34583829155,4873897026,4873897026,4453118570,1636343034,1334839268,1595367202,14691955181,1734017764,12803706154,-4873897026,13850349871,3078196562,687460904,4453118370,2315617014,5320145254]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr204,lpd6f714caafr205,lpd6f714caafr206,lpd6f714caafr69,lpd6f714caafr155],[12,42324978108,18469179372,364401259688,105378356920,145607424308,145607424308,26718711420,9818058204,17581238820,65149289532,168201537104,76822236924,178564480004,-170527646452,50871175537,13893702084,4124765424]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr205,lpd6f714caafr207,lpd6f714caafr189],[20,70541630180,23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,161292908504,-224691250752,25263799227,6874609040]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr205,lpd6f714caafr208,lpd6f714caafr69,lpd6f714caafr184,lpd6f714caafr209],[20,70541630180,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,161292908504,-224691250752,25263799227,23156170140,30781965620,6874609040]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr31,lpd6f714caafr18,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr210,lpd6f714caafr205,lpd6f714caafr211,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr212],[12,42324978108,13893702084,648344096612,291214848616,26718711420,9818058204,17581238820,415006237848,203484702148,525330497112,222429661232,145607424308,-349092126456,50871175537,18469179372,4124765424,357128960008]⟩]
private theorem lpd6f714caafk13:FQ.allOk 17 lpd6f714caafc13=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc14:List FQ.C:=[⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr213,lpd6f714caafr162,lpd6f714caafr166,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr168,lpd6f714caafr55,lpd6f714caafr78,lpd6f714caafr214],[4,14108326036,4631234028,25607412308,120000012000,8906237140,3272686068,5860412940,29243382156,116104682912,-7310845539,6156393124,1374921808,123636053844,119999988000,65149289532,29243382156]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr59,lpd6f714caafr213,lpd6f714caafr166,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr55,lpd6f714caafr78,lpd6f714caafr215,lpd6f714caafr216],[8,28216652072,9262468056,51214824616,240000024000,17812474280,6545372136,11720825880,15062741864,-65149289532,16287322383,12312786248,2749843616,239999976000,130298579064,65149289532,123636053844]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr51,lpd6f714caafr59,lpd6f714caafr213,lpd6f714caafr166,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr55,lpd6f714caafr217,lpd6f714caafr218],[20,70541630180,23156170140,128037061540,229091898468,123636053844,123636053844,44531185700,16363430340,325746447660,161292908504,-224691250752,25263799227,30781965620,6874609040,105455724624,29302064700,224691250752]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr59,lpd6f714caafr150,lpd6f714caafr213,lpd6f714caafr166,lpd6f714caafr70,lpd6f714caafr167,lpd6f714caafr80,lpd6f714caafr219,lpd6f714caafr78],[20,70541630180,23156170140,357128960008,123636053844,123636053844,44531185700,16363430340,29302064700,161292908504,128037061540,-224691250752,25263799227,30781965620,6874609040,-22581336916,-224691250752,325746447660]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr68,lpd6f714caafr180,lpd6f714caafr181,lpd6f714caafr150,lpd6f714caafr220,lpd6f714caafr213,lpd6f714caafr221,lpd6f714caafr162,lpd6f714caafr222,lpd6f714caafr69,lpd6f714caafr155,lpd6f714caafr223],[4,14108326036,6156393124,28884501592,38046564513,8906237140,1807582833,16832752394,50296888694,44440878970,125622983524,13217586728,131100369768,-25577043555,4631234028,1374921808,1465103235]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr48,lpd6f714caafr173,lpd6f714caafr68,lpd6f714caafr72,lpd6f714caafr59,lpd6f714caafr224,lpd6f714caafr205,lpd6f714caafr225,lpd6f714caafr226,lpd6f714caafr69,lpd6f714caafr155,lpd6f714caafr74,lpd6f714caafr227,lpd6f714caafr228],[4,14108326036,6156393124,90756549848,90756629844,8906237140,32574644766,63895331088,30000005000,-756614844,29999997000,-7310845539,4631234028,1374921808,26714231826,146363967156,3272686068]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr4,lpd6f714caafr68,lpd6f714caafr72,lpd6f714caafr150,lpd6f714caafr213,lpd6f714caafr162,lpd6f714caafr222,lpd6f714caafr69,lpd6f714caafr155,lpd6f714caafr74,lpd6f714caafr229,lpd6f714caafr230,lpd6f714caafr231,lpd6f714caafr232],[4,14108326036,6156393124,124795982442,8906237140,32574644766,104507451290,55530266928,168678452456,-23674275879,4631234028,1374921808,26714231826,23674299878,15492536710,1636343034,71589265440]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr48,lpd6f714caafr68,lpd6f714caafr72,lpd6f714caafr224,lpd6f714caafr205,lpd6f714caafr233,lpd6f714caafr162,lpd6f714caafr226,lpd6f714caafr69,lpd6f714caafr155,lpd6f714caafr74,lpd6f714caafr234,lpd6f714caafr235,lpd6f714caafr55],[4,14108326036,6156393124,32405803170,8906237140,32574644766,47421745132,125901805056,304431828,120952275496,-23674275879,4631234028,1374921808,26714231826,13530034302,1636343034,166256882982]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr31,lpd6f714caafr68,lpd6f714caafr72,lpd6f714caafr150,lpd6f714caafr224,lpd6f714caafr205,lpd6f714caafr162,lpd6f714caafr226,lpd6f714caafr69,lpd6f714caafr155,lpd6f714caafr74,lpd6f714caafr236,lpd6f714caafr237],[4,14108326036,6156393124,57486906052,102812381028,8906237140,32574644766,222812369028,91361991200,258026975088,208223903976,-40037706219,4631234028,1374921808,26714231826,32422428852,3272686068]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr90,lpd6f714caafr173,lpd6f714caafr68,lpd6f714caafr62,lpd6f714caafr238,lpd6f714caafr175,lpd6f714caafr150,lpd6f714caafr224,lpd6f714caafr205,lpd6f714caafr225,lpd6f714caafr162,lpd6f714caafr239,lpd6f714caafr155],[28,98758282252,32418638196,43094751868,109221579600,30813287532,62343659980,41022890580,22908802476,152015008908,400480011924,198319323292,435038475912,44570828892,480125088856,96993523725,9624452656]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr90,lpd6f714caafr173,lpd6f714caafr68,lpd6f714caafr62,lpd6f714caafr238,lpd6f714caafr175,lpd6f714caafr150,lpd6f714caafr224,lpd6f714caafr205,lpd6f714caafr225,lpd6f714caafr162,lpd6f714caafr155,lpd6f714caafr240],[28,98758282252,32418638196,43094751868,109221579600,30813287532,62343659980,41022890580,22908802476,152015008908,400480011924,198319323292,435038475912,44570828892,480125088856,9624452656,96993523725]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr181,lpd6f714caafr220,lpd6f714caafr213,lpd6f714caafr221,lpd6f714caafr241,lpd6f714caafr200,lpd6f714caafr242],[14,16209319098,21547375934,108286508818,188862855078,51175918773,51175918773,31171829990,11454401238,20511445290,158333534766,128785349376,18660565740,-72803652156,21627733383,-67965993298,-49379141126,4812226328]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr18,lpd6f714caafr153,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr63,lpd6f714caafr181,lpd6f714caafr220,lpd6f714caafr213,lpd6f714caafr221,lpd6f714caafr201,lpd6f714caafr202,lpd6f714caafr242],[42,48627957294,64642127802,324859526454,566588565234,153527756319,153527756319,93515489970,34363203714,61534335870,475000604298,386356048128,55981697220,-218410956468,64883200149,-154518838768,49379141126,14436678984]⟩,⟨[lpd6f714caafr147,lpd6f714caafr53,lpd6f714caafr148,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr205,lpd6f714caafr225,lpd6f714caafr243,lpd6f714caafr203,lpd6f714caafr242],[2,2315617014,3078196562,12803706154,29646202974,13786668714,4873897026,7310845539,7310845539,4453118570,1636343034,2930206470,10858214922,-15732111948,8421266409,2655264596,7054163018,687460904]⟩]
private theorem lpd6f714caafk14:FQ.allOk 17 lpd6f714caafc14=true:=by decide +kernel
@[reducible] private noncomputable def lpd6f714caafc15:List FQ.C:=[⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr244,lpd6f714caafr69,lpd6f714caafr184,lpd6f714caafr245,lpd6f714caafr167,lpd6f714caafr246],[5,17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,5789042535,7695491405,14043203172,1718652260,14043203172]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr244,lpd6f714caafr247,lpd6f714caafr188,lpd6f714caafr70,lpd6f714caafr189,lpd6f714caafr246],[5,17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,14043203172,5789042535,7695491405,1718652260,14043203172]⟩,⟨[lpd6f714caafr147,lpd6f714caafr46,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr59,lpd6f714caafr244,lpd6f714caafr248,lpd6f714caafr188,lpd6f714caafr191,lpd6f714caafr192,lpd6f714caafr246],[5,17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,14043203172,5789042535,7695491405,1718652260,14043203172]⟩,⟨[lpd6f714caafr147,lpd6f714caafr95,lpd6f714caafr4,lpd6f714caafr31,lpd6f714caafr173,lpd6f714caafr18,lpd6f714caafr174,lpd6f714caafr68,lpd6f714caafr50,lpd6f714caafr62,lpd6f714caafr175,lpd6f714caafr149,lpd6f714caafr244,lpd6f714caafr184,lpd6f714caafr249,lpd6f714caafr250,lpd6f714caafr195,lpd6f714caafr251,lpd6f714caafr246],[5,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,17635407545,25263799227,2878635288,5789042535,4816856117,57958634671,1718652260,14043203172]⟩]
private theorem lpd6f714caafk15:FQ.allOk 18 lpd6f714caafc15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x179:Rules53 .a 128 ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lpd6f714caafk4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0)
    ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d3x0
      ·rcases step53 r (21) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact False.elim (FQ.f2 lpd6f714caafk1 0 h.q.he.1 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut ez erz z0x0 z0x1 d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz ut ez ezr erz hz.hw z0x0 z0x1 d0x0 d2x2 d2x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut hz.hw z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d3x1 d3x5 ve vr d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d3x1 d3x5 ve vr d4x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd6f714caafk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 4 ζ h.q.hc h.q.hL h.q.hX h.b0 h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d2x3 d3x0 d3x1 d3x5 ve vr
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd6f714caafk0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 lpd6f714caafk4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0)
    ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha ut erz az z0x0 z0x1 z0x2 d0x0 d1x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd6f714caafk0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 z0x1 z0x2 d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor rb ezr erz z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ay z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2 d3x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd6f714caafk0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpd6f714caafk1 1 d1x0 d3x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·rcases step53 r (33) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d6x0
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpd6f714caafk1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpd6f714caafk6 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk z0x1 z0x2 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d0x5 ve d1x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lpd6f714caafk0 0 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos ut ay z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ut ez z0x0 z0x1 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.floor ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.floor ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so ut ez z0x0 z0x1 z0x2 d1x0 d3x1 d3x2 d3x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd6f714caafk0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpd6f714caafk1 1 d1x0 d3x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos z0x0 z0x1 z0x2 d0x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd6f714caafk3 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·rcases step53 r (33) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d6x0
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpd6f714caafk1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpd6f714caafk6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos um uk z0x1 z0x2 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d0x5 ve d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6f714caafk7 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 5 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 6 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 7 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6f714caafk15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6f714caafk15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6f714caafk15 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6f714caafk15 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd6f714caafk0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur cm ie hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lpd6f714caafk4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpd6f714caafk4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk13 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6f714caafk12 9 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpd6f714caafk0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpd6f714caafk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 6 ζ h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lpd6f714caafk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6f714caafk14 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x179

section ProofsLocalPay72PriceProofA6463x151tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpd2e64e7841r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpd2e64e7841r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpd2e64e7841r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpd2e64e7841r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpd2e64e7841r4:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpd2e64e7841r5:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpd2e64e7841r6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpd2e64e7841r7:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpd2e64e7841r8:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lpd2e64e7841r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpd2e64e7841r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpd2e64e7841r11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpd2e64e7841r12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpd2e64e7841r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpd2e64e7841r14:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpd2e64e7841r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpd2e64e7841r16:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lpd2e64e7841r17:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lpd2e64e7841r18:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lpd2e64e7841r19:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpd2e64e7841r20:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lpd2e64e7841r21:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpd2e64e7841r22:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lpd2e64e7841r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (6) (.k 64))
private noncomputable def lpd2e64e7841r24:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpd2e64e7841r25:FQ.R:=.le (.v 4) (.k 53)
private noncomputable def lpd2e64e7841r26:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def lpd2e64e7841r27:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpd2e64e7841r28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpd2e64e7841r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpd2e64e7841r30:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpd2e64e7841r31:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpd2e64e7841r32:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpd2e64e7841r33:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpd2e64e7841r34:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpd2e64e7841r35:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpd2e64e7841r36:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lpd2e64e7841r37:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpd2e64e7841r38:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpd2e64e7841r39:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpd2e64e7841r40:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpd2e64e7841r41:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpd2e64e7841r42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpd2e64e7841r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd2e64e7841r44:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpd2e64e7841r45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpd2e64e7841r46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpd2e64e7841r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpd2e64e7841r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpd2e64e7841r49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpd2e64e7841r50:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpd2e64e7841r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lpd2e64e7841r52:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpd2e64e7841r53:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpd2e64e7841r54:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpd2e64e7841r55:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lpd2e64e7841r56:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpd2e64e7841r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpd2e64e7841r58:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def lpd2e64e7841r59:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpd2e64e7841r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 64))
private noncomputable def lpd2e64e7841r61:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpd2e64e7841r62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-15855522915) (.v 2))) (.mul (14347713530) (.v 3))) (.mul (19809077317) (.sub (.v 4) (.v 5)))) (.mul (-34156790447) (.v 6))) (.mul (-2374622203) (.sub (.v 7) (.v 5)))) (.mul (4802022459) (.v 8))) (.mul (738121671) (.v 9))) (.mul (1595821358) (.v 10))) (.mul (2744012844) (.v 11))) (.mul (1293585501) (.v 12))) (.mul (1829341889) (.v 13))) (.mul (457335472) (.v 14))) (.k 0)
private noncomputable def lpd2e64e7841r63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpd2e64e7841r64:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpd2e64e7841r65:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpd2e64e7841r66:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpd2e64e7841r67:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpd2e64e7841r68:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpd2e64e7841r69:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd2e64e7841r70:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpd2e64e7841r71:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpd2e64e7841r72:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpd2e64e7841r73:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpd2e64e7841r74:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpd2e64e7841r75:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpd2e64e7841r76:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def lpd2e64e7841r77:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpd2e64e7841r78:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpd2e64e7841r79:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpd2e64e7841r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpd2e64e7841r81:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r82:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def lpd2e64e7841r83:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd2e64e7841r84:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpd2e64e7841r85:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd2e64e7841r86:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpd2e64e7841r87:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpd2e64e7841r88:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpd2e64e7841r89:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lpd2e64e7841r90:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpd2e64e7841r91:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpd2e64e7841r92:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpd2e64e7841r93:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpd2e64e7841r94:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpd2e64e7841r95:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lpd2e64e7841r96:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r97:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpd2e64e7841r98:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpd2e64e7841r99:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def lpd2e64e7841r100:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpd2e64e7841r101:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpd2e64e7841r102:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpd2e64e7841r103:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpd2e64e7841r104:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def lpd2e64e7841r105:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpd2e64e7841r106:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpd2e64e7841r107:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpd2e64e7841r108:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpd2e64e7841r109:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd2e64e7841r110:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpd2e64e7841r111:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r112:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpd2e64e7841r113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd2e64e7841r114:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpd2e64e7841r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpd2e64e7841r116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd2e64e7841r117:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpd2e64e7841r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd2e64e7841r119:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd2e64e7841r120:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd2e64e7841r121:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd2e64e7841r122:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd2e64e7841r124:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpd2e64e7841r125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd2e64e7841r126:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd2e64e7841r127:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd2e64e7841r128:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpd2e64e7841r129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r130:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r131:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpd2e64e7841r132:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpd2e64e7841r133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r134:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpd2e64e7841r135:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpd2e64e7841r136:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd2e64e7841r137:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd2e64e7841r138:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpd2e64e7841r139:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpd2e64e7841r140:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd2e64e7841r141:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpd2e64e7841r142:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpd2e64e7841r143:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpd2e64e7841r144:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpd2e64e7841r145:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-15855522915) (.v 2))) (.mul (14347713530) (.v 3))) (.mul (19809077317) (.sub (.v 4) (.v 5)))) (.mul (-34156790447) (.v 6))) (.mul (-2374622203) (.sub (.v 7) (.v 5)))) (.mul (4802022459) (.v 8))) (.mul (120) (.v 6))) (.mul (738121671) (.v 9))) (.mul (1595821358) (.v 10))) (.mul (-17522399556) (.v 11))) (.mul (2744012844) (.v 12))) (.mul (1293585501) (.v 13))) (.mul (1829341889) (.v 14))) (.mul (457335472) (.v 15))) (.k 0)
private noncomputable def lpd2e64e7841r146:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpd2e64e7841r147:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpd2e64e7841r148:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpd2e64e7841r149:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpd2e64e7841r150:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpd2e64e7841r151:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpd2e64e7841r152:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd2e64e7841r153:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r154:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpd2e64e7841r155:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpd2e64e7841r156:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lpd2e64e7841r157:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpd2e64e7841r158:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpd2e64e7841r159:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpd2e64e7841r160:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r161:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lpd2e64e7841r162:FQ.R:=.le (.mul (15) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r163:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpd2e64e7841r164:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpd2e64e7841r165:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpd2e64e7841r166:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpd2e64e7841r167:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpd2e64e7841r168:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lpd2e64e7841r169:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpd2e64e7841r170:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpd2e64e7841r171:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpd2e64e7841r172:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpd2e64e7841r173:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def lpd2e64e7841r174:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpd2e64e7841r175:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpd2e64e7841r176:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd2e64e7841r177:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lpd2e64e7841r178:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpd2e64e7841r179:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r180:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpd2e64e7841r181:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpd2e64e7841r182:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r183:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r184:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpd2e64e7841r185:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lpd2e64e7841r186:FQ.R:=.le (.mul (7) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r187:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r188:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpd2e64e7841r189:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpd2e64e7841r190:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpd2e64e7841r191:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpd2e64e7841r192:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpd2e64e7841r193:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpd2e64e7841r194:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpd2e64e7841r195:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpd2e64e7841r196:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpd2e64e7841r197:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpd2e64e7841r198:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpd2e64e7841r199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpd2e64e7841r200:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpd2e64e7841r201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpd2e64e7841r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpd2e64e7841r203:FQ.R:=.le (.mul (3) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r204:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpd2e64e7841r205:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd2e64e7841r206:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpd2e64e7841r207:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpd2e64e7841r208:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd2e64e7841r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpd2e64e7841r210:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd2e64e7841r211:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r212:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpd2e64e7841r213:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpd2e64e7841r214:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def lpd2e64e7841r215:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpd2e64e7841r216:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpd2e64e7841r217:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd2e64e7841r218:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpd2e64e7841r219:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpd2e64e7841r220:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd2e64e7841r221:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpd2e64e7841r222:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpd2e64e7841r223:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd2e64e7841r224:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd2e64e7841r225:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpd2e64e7841r226:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def lpd2e64e7841r227:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpd2e64e7841r228:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lpd2e64e7841r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpd2e64e7841r230:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lpd2e64e7841r231:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lpd2e64e7841r232:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpd2e64e7841r233:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def lpd2e64e7841r234:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lpd2e64e7841r235:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpd2e64e7841r236:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lpd2e64e7841r237:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpd2e64e7841r238:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lpd2e64e7841r239:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lpd2e64e7841c0:List FQ.C:=[⟨[lpd2e64e7841r0,lpd2e64e7841r1],[1,1]⟩,⟨[lpd2e64e7841r1,lpd2e64e7841r0],[1,1]⟩,⟨[lpd2e64e7841r2,lpd2e64e7841r3],[1,1]⟩]
private theorem lpd2e64e7841k0:FQ.allOk 1 lpd2e64e7841c0=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c1:List FQ.C:=[⟨[lpd2e64e7841r0,lpd2e64e7841r4,lpd2e64e7841r5],[2,1,1]⟩,⟨[lpd2e64e7841r6,lpd2e64e7841r7,lpd2e64e7841r8],[1,1,1]⟩]
private theorem lpd2e64e7841k1:FQ.allOk 2 lpd2e64e7841c1=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c2:List FQ.C:=[⟨[lpd2e64e7841r9,lpd2e64e7841r10],[1,1]⟩,⟨[lpd2e64e7841r11,lpd2e64e7841r12,lpd2e64e7841r13,lpd2e64e7841r14],[3,1,1,2]⟩]
private theorem lpd2e64e7841k2:FQ.allOk 3 lpd2e64e7841c2=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c3:List FQ.C:=[⟨[lpd2e64e7841r15,lpd2e64e7841r16,lpd2e64e7841r17,lpd2e64e7841r18,lpd2e64e7841r19,lpd2e64e7841r20],[2,2,-1,1,1,4]⟩,⟨[lpd2e64e7841r21,lpd2e64e7841r22,lpd2e64e7841r23,lpd2e64e7841r24,lpd2e64e7841r25,lpd2e64e7841r26],[4,8,-1,4,4,8]⟩]
private theorem lpd2e64e7841k3:FQ.allOk 5 lpd2e64e7841c3=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c4:List FQ.C:=[⟨[lpd2e64e7841r15,lpd2e64e7841r27,lpd2e64e7841r28,lpd2e64e7841r29,lpd2e64e7841r30],[4,4,4,1,4]⟩,⟨[lpd2e64e7841r11,lpd2e64e7841r31,lpd2e64e7841r32,lpd2e64e7841r33,lpd2e64e7841r34,lpd2e64e7841r35,lpd2e64e7841r36],[5,3,3,3,4,1,6]⟩,⟨[lpd2e64e7841r11,lpd2e64e7841r31,lpd2e64e7841r37,lpd2e64e7841r38,lpd2e64e7841r39,lpd2e64e7841r40],[2,1,1,1,-3,1]⟩]
private theorem lpd2e64e7841k4:FQ.allOk 6 lpd2e64e7841c4=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c5:List FQ.C:=[⟨[lpd2e64e7841r15,lpd2e64e7841r41,lpd2e64e7841r42,lpd2e64e7841r33,lpd2e64e7841r43,lpd2e64e7841r44,lpd2e64e7841r45,lpd2e64e7841r46,lpd2e64e7841r47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd2e64e7841r15,lpd2e64e7841r41,lpd2e64e7841r42,lpd2e64e7841r33,lpd2e64e7841r43,lpd2e64e7841r44,lpd2e64e7841r45,lpd2e64e7841r46,lpd2e64e7841r48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd2e64e7841r49,lpd2e64e7841r50,lpd2e64e7841r22,lpd2e64e7841r51,lpd2e64e7841r52,lpd2e64e7841r53,lpd2e64e7841r54,lpd2e64e7841r55],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpd2e64e7841k5:FQ.allOk 8 lpd2e64e7841c5=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c6:List FQ.C:=[⟨[lpd2e64e7841r11,lpd2e64e7841r31,lpd2e64e7841r32,lpd2e64e7841r33,lpd2e64e7841r56,lpd2e64e7841r57,lpd2e64e7841r58,lpd2e64e7841r59,lpd2e64e7841r60,lpd2e64e7841r61],[10,14,6,6,2,2,12,-6,1,10]⟩]
private theorem lpd2e64e7841k6:FQ.allOk 9 lpd2e64e7841c6=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c7:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r64,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r70,lpd2e64e7841r71,lpd2e64e7841r72,lpd2e64e7841r73,lpd2e64e7841r74],[1,4802022459,5843212073,17589147591,80,2744012844,738121671,1595821358,80,17434455194,16722335253,-14347713210,1293585501,1829341889,457335472]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r64,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r70,lpd2e64e7841r71,lpd2e64e7841r72,lpd2e64e7841r73,lpd2e64e7841r75,lpd2e64e7841r76],[1,4802022459,5843212073,17589147591,80,738121671,1595821358,80,17434455194,16722335253,-14347713210,1293585501,1829341889,2744012844,457335472]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r15,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r85,lpd2e64e7841r53],[12,57624269508,15523026012,448288984570,31711046630,31711046630,32928154128,8857460052,63422088460,-27187617275,21952102668,5488025664,346459396904,170913748776,19149856296,105534888906]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r85,lpd2e64e7841r87],[4,19208089836,5174342004,91686428706,254772968198,68313581694,68313581694,10976051376,2952486684,44940733082,19809077317,7317367556,1829341888,56971249592,6383285432,138051402150]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r15,lpd2e64e7841r88,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r24,lpd2e64e7841r89],[4,19208089836,5174342004,93110669068,66889342932,10976051376,2952486684,6383285432,2374622203,7317367556,1829341888,136627161788,69737820456,63422091660,66889341332]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r15,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r90,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r91,lpd2e64e7841r92],[4,19208089836,5174342004,93110669068,10976051376,2952486684,6383285432,66889342932,2374622203,7317367556,1829341888,69737820456,69737820456,-70356594204,66889341332]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r15,lpd2e64e7841r88,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r53,lpd2e64e7841r24],[2,9604044918,2587171002,80000005200,800,5488025688,1476243342,3191642716,-7173856565,3658683778,914670944,68313580894,34868910228,33444670666,31711045830]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r87],[4,19208089836,5174342004,91686428706,254772968198,68313581694,68313581694,10976051376,2952486684,6383285432,44940733082,19809077317,7317367556,1829341888,69737820456,138051402150]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r94,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r24,lpd2e64e7841r95],[4,19208089836,5174342004,66889341332,93110669068,10976051376,2952486684,2848477524,66889342932,2374622203,7317367556,1829341888,69737820456,63422091660,6383285432]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r66,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r85,lpd2e64e7841r53],[12,57624269508,15523026012,21952102668,448288984570,31711046630,31711046630,8857460052,63422088460,-27187617275,32928154128,5488025664,346459396904,170913748776,19149856296,105534888906]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r66,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r85,lpd2e64e7841r87],[4,19208089836,5174342004,7317367556,91686428706,254772968198,68313581694,68313581694,2952486684,44940733082,19809077317,10976051376,1829341888,56971249592,6383285432,138051402150]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r88,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r24,lpd2e64e7841r89],[4,19208089836,5174342004,7317367556,93110669068,66889342932,2952486684,6383285432,2374622203,10976051376,1829341888,136627161788,69737820456,63422091660,66889341332]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r90,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r91,lpd2e64e7841r92],[4,19208089836,5174342004,7317367556,93110669068,2952486684,6383285432,66889342932,2374622203,10976051376,1829341888,69737820456,69737820456,-70356594204,66889341332]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r88,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r84,lpd2e64e7841r53,lpd2e64e7841r24],[2,9604044918,2587171002,3658683778,80000005200,800,1476243342,3191642716,-7173856565,5488025688,914670944,68313580894,34868910228,33444670666,31711045830]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r87],[4,19208089836,5174342004,7317367556,91686428706,254772968198,68313581694,68313581694,2952486684,6383285432,44940733082,19809077317,10976051376,1829341888,69737820456,138051402150]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r94,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r24,lpd2e64e7841r95],[4,19208089836,5174342004,7317367556,66889341332,93110669068,2952486684,2848477524,66889342932,2374622203,10976051376,1829341888,69737820456,63422091660,6383285432]⟩]
private theorem lpd2e64e7841k7:FQ.allOk 15 lpd2e64e7841c7=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c8:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r97,lpd2e64e7841r94,lpd2e64e7841r79,lpd2e64e7841r98,lpd2e64e7841r99,lpd2e64e7841r100],[4,19208089836,5174342004,7317367556,73205070128,86794940272,10976051376,2952486684,4959046670,1424238762,66889342932,63422091660,69737820456,19809077317,1829341888]⟩]
private theorem lpd2e64e7841k8:FQ.allOk 15 lpd2e64e7841c8=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c9:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r103,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r106],[2,9604044918,2587171002,3658683778,156910096826,1086993634750,703126235368,5488025688,1476243342,17434455114,207789222606,17434455114,-42042766993,914670944,14242812398,17434455114]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r79,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r109,lpd2e64e7841r110],[4,19208089836,5174342004,7317367556,48789678636,59707533968,10976051376,111176643192,6383285432,10688086776,42703718396,40212953616,-55674104963,1829341888,984162228,125939076612]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r111,lpd2e64e7841r112],[2,9604044918,2587171002,3658683778,13108999187,791790932,108990464202,20106476808,5488025688,17434455114,77731971726,-14555073475,914670944,14242812398,738121671,7381216710]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r113],[2,9604044918,2587171002,3658683778,46324474382,115579889980,6589425778,5344043388,5488025688,7381216710,17434455114,77731971726,-14555073475,914670944,14242812398,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r114,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r115,lpd2e64e7841r116],[20,96040449180,25871710020,36586837780,383454608300,155542251520,54880256880,139706424880,111416774340,174344551140,350282533300,-145550734750,9146709440,142428123980,3294712889,4086503821]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r117,lpd2e64e7841r118],[2,9604044918,2587171002,3658683778,24180824252,86055023140,6589425778,9034651743,5488025688,17434455114,55588321596,-14555073475,914670944,14242812398,11071825065,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r119],[4,19208089836,5174342004,7317367556,8995159384,142585179440,13178851556,40212953616,10976051376,9841622280,34868910228,96414209772,-29110146950,1829341888,28485624796,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r120],[8,38416179672,10348684008,14634735112,37673563328,324536848000,26357703112,80425907232,21952102752,9841622280,69737820456,212511664104,-58220293900,3658683776,56971249592,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r121,lpd2e64e7841r112],[2,9604044918,2587171002,3658683778,46324474382,791790932,108990464202,20106476808,5488025688,17434455114,77731971726,-14555073475,914670944,14242812398,738121671,7381216710]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r116],[2,9604044918,2587171002,3658683778,2037174122,71292589720,6589425778,20106476808,5488025688,7381216710,17434455114,48207104886,-14555073475,914670944,14242812398,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r117,lpd2e64e7841r122,lpd2e64e7841r118],[20,96040449180,25871710020,36586837780,27651904735,662867458060,255082161880,54880256880,174344551140,489988958180,-145550734750,9146709440,142428123980,11876863980,3294712889,4086503821]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r123,lpd2e64e7841r112],[2,9604044918,2587171002,3658683778,2037174122,791790932,64703163942,34868910228,5488025688,17434455114,48207104886,-14555073475,914670944,14242812398,738121671,7381216710]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r124,lpd2e64e7841r115,lpd2e64e7841r116],[20,96040449180,25871710020,36586837780,383454608300,266959025860,54880256880,139706424880,174344551140,350282533300,-145550734750,9146709440,142428123980,111416774340,3294712889,4086503821]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r122,lpd2e64e7841r125],[4,19208089836,5174342004,7317367556,383739889,1583581864,129406327884,54975387036,10976051376,34868910228,96414209772,-29110146950,1829341888,28485624796,738121671,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r122,lpd2e64e7841r126,lpd2e64e7841r112],[130,624262919670,168166115130,237814445570,121309679585,4005471899670,2113487904520,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,7579164443,378254236430]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r122,lpd2e64e7841r127,lpd2e64e7841r112],[280,1344566288520,362203940280,512215728920,389545169680,9280144412840,4412204758480,768323596320,2440823715960,6859845414520,-2037710286500,128053932160,1993993735720,12387060624,7579164443,674778396440]⟩]
private theorem lpd2e64e7841k9:FQ.allOk 16 lpd2e64e7841c9=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c10:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r65,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r108,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r122,lpd2e64e7841r128,lpd2e64e7841r121],[34,163268763606,43981907034,62197624226,426808588004,1414513153386,93296436696,54257926172,415622285636,504196879756,494747235022,-247436249075,15549406048,10333703554,332154755150,2214364853]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r128,lpd2e64e7841r123],[2,9604044918,2587171002,3658683778,2037174122,791790932,64703163942,20106476808,5488025688,17434455114,48207104886,-14555073475,914670944,14242812398,7381216710,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r122,lpd2e64e7841r128,lpd2e64e7841r126],[130,624262919670,168166115130,237814445570,121309679585,4005471899670,1356979431660,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,378254236430,7579164443]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r117,lpd2e64e7841r128,lpd2e64e7841r127],[8,38416179672,10348684008,14634735112,21157482496,265146983224,72167866816,21952102752,69737820456,195995583272,-58220293900,3658683776,56971249592,8258040416,26357703112,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r114,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r117,lpd2e64e7841r129],[2,9604044918,2587171002,3658683778,86055023140,6589426578,5488025688,2445225165,17434455114,6589425778,55588321596,-14555073475,914670944,14242812398,11071825065,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r116],[2,9604044918,2587171002,3658683778,8626599900,71292589720,20106476808,5488025688,7381216710,17434455114,6589425778,48207104886,-14555073475,914670944,14242812398,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r130,lpd2e64e7841r118],[22,105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,2214365013,5904973368]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r119],[4,19208089836,5174342004,7317367556,22174010940,142585179440,40212953616,10976051376,9841622280,34868910228,13178851556,96414209772,-29110146950,1829341888,28485624796,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r120],[8,38416179672,10348684008,14634735112,64031266440,324536848000,80425907232,21952102752,9841622280,69737820456,26357703112,212511664104,-58220293900,3658683776,56971249592,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r113],[2,9604044918,2587171002,3658683778,52913900160,115579889980,5344043388,5488025688,7381216710,17434455114,6589425778,77731971726,-14555073475,914670944,14242812398,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r130,lpd2e64e7841r125],[22,105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,2214365013,5904973368]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r130,lpd2e64e7841r126,lpd2e64e7841r112],[250,1200505614750,323396375250,457335472250,291047582825,7687427979630,4110607606360,686003211000,2179306889250,5825654354190,-1819384184375,114333868000,1780351549750,2502921957,14960381153,798649002680]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r130,lpd2e64e7841r127,lpd2e64e7841r112],[520,2497051678680,672664460520,951257782280,1024269644560,17234553909560,8406444162160,1426886678880,4532958329640,12739712912680,-3784319103500,237814445440,3703131223480,12387060624,14960381153,1589380096040]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r131,lpd2e64e7841r121],[2,9604044918,2587171002,3658683778,71142545948,16341515438,51668517770,5488025688,7381216710,3191642716,27946084460,31407497344,-14555073475,914670944,77731971726,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r131,lpd2e64e7841r123],[2,9604044918,2587171002,3658683778,11303271259,10840379671,5488025688,7381216710,3191642716,38459814710,41617679108,15855522915,-14555073475,914670944,48207104886,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r56,lpd2e64e7841r132,lpd2e64e7841r65,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r131,lpd2e64e7841r125],[2,9604044918,2587171002,3658683778,33446921389,22143650930,22143650130,5488025688,3191642716,12394110031,15551974429,15855522915,-14555073475,914670944,77731971726,738121671]⟩]
private theorem lpd2e64e7841k10:FQ.allOk 16 lpd2e64e7841c10=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c11:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r131,lpd2e64e7841r126],[4,19208089836,5174342004,7317367556,27527353658,21680759342,10976051376,9841622280,6383285432,76919629420,83235358216,31711045830,-29110146950,1829341888,96414209772,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r15,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r107,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r108,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r131,lpd2e64e7841r127],[8,38416179672,10348684008,14634735112,74737951876,118099470560,21952102752,9841622280,12766570864,98784551524,111416009116,63422091660,-58220293900,3658683776,212511664104,246040557]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r133,lpd2e64e7841r118],[20,96040449180,25871710020,36586837780,208056074715,860550231400,201064768080,54880256880,174344551140,65894257780,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r133,lpd2e64e7841r118],[20,96040449180,25871710020,36586837780,142161816935,860550231400,65894257780,201064768080,54880256880,174344551140,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r133,lpd2e64e7841r125],[20,96040449180,25871710020,36586837780,142161816935,860550231400,65894257780,201064768080,54880256880,174344551140,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r133,lpd2e64e7841r126,lpd2e64e7841r112],[190,912384267210,245781245190,347574958910,206178631205,5846449939650,3162106194580,521362440360,1656273235830,4429499646750,-1382731980125,86893739680,1353067177810,2502921957,11269772798,625995448910]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r105,lpd2e64e7841r133,lpd2e64e7841r127,lpd2e64e7841r112],[200,960404491800,258717100200,365868377800,353453703560,6628674580600,3328532836400,548802568800,1743445511400,4899889581800,-1455507347500,91467094400,1424281239800,6193530312,5634886399,658942577800]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r132,lpd2e64e7841r65,lpd2e64e7841r134,lpd2e64e7841r135,lpd2e64e7841r136,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r82,lpd2e64e7841r137],[6,28812134754,7761513006,10976051334,77440827978,452888287166,25155792357,2738058490,16464077064,2034997989,11265599684,23436305631,268377912486,-49528886643,2744012832,2393732037]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r70,lpd2e64e7841r103,lpd2e64e7841r104,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r105,lpd2e64e7841r106],[2,9604044918,2587171002,3658683778,156910096826,1086993634750,703126235368,1476243342,17434455114,207789222606,17434455114,-42042766993,5488025688,914670944,14242812398,17434455114]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r132,lpd2e64e7841r97,lpd2e64e7841r79,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r105,lpd2e64e7841r109],[2,9604044918,2587171002,3658683778,122961106690,25849438890,5344043388,7381216710,17434455114,2883637018,62969538306,-12094667905,5488025688,914670944,14242812398,492081114]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r56,lpd2e64e7841r132,lpd2e64e7841r134,lpd2e64e7841r108,lpd2e64e7841r70,lpd2e64e7841r104,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r138],[18,86436404262,23284539018,32928154002,90813986014,1265971190264,179437125634,86211300776,19669475510,11690368720,148930989236,537035749314,-103903661905,49392231192,8232038496,1595821358]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r101,lpd2e64e7841r42,lpd2e64e7841r56,lpd2e64e7841r65,lpd2e64e7841r134,lpd2e64e7841r135,lpd2e64e7841r139,lpd2e64e7841r79,lpd2e64e7841r108,lpd2e64e7841r70,lpd2e64e7841r140,lpd2e64e7841r76],[24,115248539016,31046052024,43904205336,385094689057,1675937126728,71570611665,65856308256,12927456030,12927456030,1595821358,340318186852,199397205471,652214811432,127899406820,10976051328]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117],[2,9604044918,2587171002,68313580894,46555334534,12881849458,11148223822,11148223822,5488025688,1476243342,3191642716,21408822171,3658683778,914670944,34868910228,92034268100,46017134050]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r122],[4,19208089836,5174342004,129245945078,16346015284,45446943476,27217258784,27217258784,10976051376,6383285432,44047847127,7317367556,1829341888,69737820456,238197458740,96955079240,1476243342]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r130],[2,9604044918,2587171002,64622972539,791790932,32565094018,16069034962,16069034962,5488025688,3191642716,26329633311,3658683778,914670944,34868910228,131400757220,36175511770,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r65,lpd2e64e7841r67,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r133],[4,19208089836,5174342004,116067093522,97992284152,37058881064,37058881064,10976051376,6383285432,13178851556,53889469407,7317367556,1829341888,69737820456,257880703300,77271834680,1476243342]⟩]
private theorem lpd2e64e7841k11:FQ.allOk 16 lpd2e64e7841c11=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c12:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r65,lpd2e64e7841r94,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r83,lpd2e64e7841r142,lpd2e64e7841r143,lpd2e64e7841r24,lpd2e64e7841r137,lpd2e64e7841r144],[4,19208089836,5174342004,111176641592,57680828860,10976051376,244038543972,17137055623,7317367556,1829341888,10688086776,203825590356,14762433420,63422091660,2952486684,5426661304]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117],[2,9604044918,2587171002,3658683778,68313580894,46555334534,12881849458,11148223822,11148223822,1476243342,3191642716,21408822171,5488025688,914670944,34868910228,92034268100,46017134050]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r122],[4,19208089836,5174342004,7317367556,129245945078,16346015284,45446943476,27217258784,27217258784,6383285432,44047847127,10976051376,1829341888,69737820456,238197458740,96955079240,1476243342]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r67,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r130],[2,9604044918,2587171002,3658683778,64622972539,791790932,32565094018,16069034962,16069034962,3191642716,26329633311,5488025688,914670944,34868910228,131400757220,36175511770,738121671]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r67,lpd2e64e7841r79,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r141,lpd2e64e7841r117,lpd2e64e7841r133],[4,19208089836,5174342004,7317367556,116067093522,97992284152,37058881064,37058881064,6383285432,13178851556,53889469407,10976051376,1829341888,69737820456,257880703300,77271834680,1476243342]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r94,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r83,lpd2e64e7841r142,lpd2e64e7841r143,lpd2e64e7841r24,lpd2e64e7841r137,lpd2e64e7841r144],[4,19208089836,5174342004,7317367556,111176641592,57680828860,244038543972,17137055623,10976051376,1829341888,10688086776,203825590356,14762433420,63422091660,2952486684,5426661304]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r147,lpd2e64e7841r94,lpd2e64e7841r148,lpd2e64e7841r75,lpd2e64e7841r149,lpd2e64e7841r150,lpd2e64e7841r151],[1,1293585501,1829341889,35869481156,5181280779,2374622203,2374622203,2744012844,738121671,1595821358,4644343274,9598469124,4802022459,26897777537,1712690829,457335472,19809077317]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r148,lpd2e64e7841r75,lpd2e64e7841r152,lpd2e64e7841r153,lpd2e64e7841r151],[1,1293585501,1829341889,34156790327,269100242,6440924729,5574111911,5574111911,2744012844,738121671,14242812398,1595821358,4802022459,33296756953,799872427,457335472,23008567025]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r148,lpd2e64e7841r154,lpd2e64e7841r155,lpd2e64e7841r156,lpd2e64e7841r157,lpd2e64e7841r73,lpd2e64e7841r153],[8,14634735112,168652355548,186221338136,6934502544,33444671466,21952102752,5904973368,113942499184,12766570864,38416179672,33444671466,101763016776,71157295602,-11973091327,10348684008,3658683776]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r158,lpd2e64e7841r159,lpd2e64e7841r160,lpd2e64e7841r161,lpd2e64e7841r162,lpd2e64e7841r53,lpd2e64e7841r91,lpd2e64e7841r84,lpd2e64e7841r163],[1,4802022459,34156790327,40000003000,2744012844,738121671,1595821358,-14347713530,17522399556,1293585501,1829341889,457335472,16722335733,15855522915,17434455114,34156790847]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r158,lpd2e64e7841r159,lpd2e64e7841r160,lpd2e64e7841r161,lpd2e64e7841r162,lpd2e64e7841r87,lpd2e64e7841r84,lpd2e64e7841r0],[2,9604044918,68313580654,104916117558,34156790847,34156790847,5488025688,1476243342,3191642716,39618154634,35044799112,2587171002,3658683778,914670944,69025701075,34868910228,22470366541]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r114,lpd2e64e7841r158,lpd2e64e7841r159,lpd2e64e7841r160,lpd2e64e7841r161,lpd2e64e7841r162,lpd2e64e7841r84,lpd2e64e7841r164],[1,4802022459,11148223302,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,23008567025,-3199489708,17522399556,1293585501,1829341889,457335472,17434455114,23277667267]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r147,lpd2e64e7841r94,lpd2e64e7841r136,lpd2e64e7841r158,lpd2e64e7841r159,lpd2e64e7841r160,lpd2e64e7841r161,lpd2e64e7841r162,lpd2e64e7841r142,lpd2e64e7841r165],[1,4802022459,34156790327,5843212153,2744012844,738121671,15855522915,16722335733,17434455114,2374622203,17522399556,1293585501,1829341889,457335472,50012313762,1595821358]⟩]
private theorem lpd2e64e7841k12:FQ.allOk 16 lpd2e64e7841c12=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c13:List FQ.C:=[⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r65,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r166,lpd2e64e7841r80,lpd2e64e7841r81,lpd2e64e7841r82,lpd2e64e7841r84,lpd2e64e7841r110,lpd2e64e7841r167,lpd2e64e7841r24,lpd2e64e7841r168],[4,19208089836,5174342004,136627161788,160000012000,10976051376,2952486684,6383285432,66889342932,-31070049263,7317367556,1829341888,69737820456,66889342932,66889342932,63422091660,203516506320]⟩,⟨[lpd2e64e7841r62,lpd2e64e7841r63,lpd2e64e7841r77,lpd2e64e7841r96,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r166,lpd2e64e7841r80,lpd2e64e7841r75,lpd2e64e7841r76,lpd2e64e7841r84,lpd2e64e7841r110,lpd2e64e7841r167,lpd2e64e7841r24,lpd2e64e7841r168],[4,19208089836,5174342004,7317367556,136627161788,160000012000,2952486684,6383285432,66889342932,-31070049263,10976051376,1829341888,69737820456,66889342932,66889342932,63422091660,203516506320]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r148,lpd2e64e7841r75,lpd2e64e7841r171,lpd2e64e7841r150,lpd2e64e7841r172],[2,2587171002,3658683778,68313580654,18945054104,61318526774,15987310354,20351650632,20351650632,5488025688,1476243342,3191642716,11622970076,9604044918,29779806666,3001968551,914670944,27610280430]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r148,lpd2e64e7841r75,lpd2e64e7841r173,lpd2e64e7841r153,lpd2e64e7841r172],[2,2587171002,3658683778,68313580654,18945054104,61318526774,15987310354,20351650632,20351650632,5488025688,1476243342,3191642716,11622970076,9604044918,29779806666,3001968551,914670944,27610280430]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r174,lpd2e64e7841r97,lpd2e64e7841r147,lpd2e64e7841r170,lpd2e64e7841r148,lpd2e64e7841r149,lpd2e64e7841r155,lpd2e64e7841r156,lpd2e64e7841r175,lpd2e64e7841r176,lpd2e64e7841r153],[2,2587171002,3658683778,69492062364,40414370116,5488025688,1476243342,3191642716,24056894770,1476243342,9604044918,6177907718,25440754194,3523182666,51159591570,10126343449,914670944]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r73,lpd2e64e7841r177,lpd2e64e7841r178,lpd2e64e7841r179,lpd2e64e7841r180],[2,9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,2587171002,3658683778,23008567025,914670944,23008567025]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r181,lpd2e64e7841r182,lpd2e64e7841r74,lpd2e64e7841r183,lpd2e64e7841r180],[2,9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,23008567025,2587171002,3658683778,914670944,23008567025]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r184,lpd2e64e7841r182,lpd2e64e7841r185,lpd2e64e7841r186,lpd2e64e7841r180],[2,9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,23008567025,2587171002,3658683778,914670944,23008567025]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r97,lpd2e64e7841r148,lpd2e64e7841r158,lpd2e64e7841r187,lpd2e64e7841r188,lpd2e64e7841r189,lpd2e64e7841r190,lpd2e64e7841r180,lpd2e64e7841r191],[2,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,9604044918,-6398979416,2587171002,3658683778,6860032478,914670944,23008567025,14933370357]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r189,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r194],[1,11148223302,269100242,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,5574111911,23008567025,-3199489708,1829341889,3430016239,457335472,1293585501,2744012833,-4802022459]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r53,lpd2e64e7841r91,lpd2e64e7841r84,lpd2e64e7841r163],[1,34156790327,40000003000,2744012844,738121671,1595821358,-14347713530,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,16722335733,15855522915,17434455114,34156790847]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r87,lpd2e64e7841r84,lpd2e64e7841r0],[2,68313580654,104916117558,34156790847,34156790847,5488025688,1476243342,3191642716,39618154634,3658683778,914670944,2587171002,5488025666,-3658684172,3201348306,69025701075,34868910228,22470366541]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r114,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r84,lpd2e64e7841r164],[1,11148223302,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,23008567025,-3199489708,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,17434455114,23277667267]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r147,lpd2e64e7841r94,lpd2e64e7841r136,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r142,lpd2e64e7841r165],[1,34156790327,5843212153,2744012844,738121671,15855522915,16722335733,17434455114,2374622203,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,50012313762,1595821358]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r68,lpd2e64e7841r69,lpd2e64e7841r148,lpd2e64e7841r158,lpd2e64e7841r188,lpd2e64e7841r190,lpd2e64e7841r192,lpd2e64e7841r193,lpd2e64e7841r197],[1,11148223302,269100242,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,5574111911,23008567025,1372006220,-3199489708,1829341889,457335472,1293585501,2744012833,3430016239]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r198,lpd2e64e7841r199,lpd2e64e7841r200,lpd2e64e7841r157,lpd2e64e7841r73,lpd2e64e7841r153],[42,201684943278,76832359338,1051678732458,1262925630774,815271016184,49458093632,115248539448,31001110182,67024497036,199399373572,428670888344,382906461276,12449729090,-582305834848,65531285389,54330591042,19208089824]⟩]
private theorem lpd2e64e7841k13:FQ.allOk 17 lpd2e64e7841c13=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c14:List FQ.C:=[⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r201,lpd2e64e7841r183],[6,28812134754,7761513006,10976051334,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,28485624796,60527285244,54345216494,-82830841290,9005905653,2744012832]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r202,lpd2e64e7841r73,lpd2e64e7841r177,lpd2e64e7841r203],[6,28812134754,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,28485624796,60527285244,54345216494,-82830841290,9005905653,7761513006,10976051334,2744012832]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r81,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r75,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r204,lpd2e64e7841r74,lpd2e64e7841r179,lpd2e64e7841r84,lpd2e64e7841r205],[2,9604044918,2587171002,46555333494,48288960170,6555331534,40000003000,5488025688,1476243342,3191642716,18065866956,20000001500,-26555333034,2826143985,3658683778,914670944,34868910228,1758245660]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r81,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r93,lpd2e64e7841r75,lpd2e64e7841r200,lpd2e64e7841r204,lpd2e64e7841r74,lpd2e64e7841r179,lpd2e64e7841r165,lpd2e64e7841r206],[2,9604044918,2587171002,68313580654,18945054104,49695556698,20351650632,20351650632,5488025688,1476243342,34868910228,20175761748,-27610280430,3001968551,3658683778,914670944,3191642716,27610280430]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r174,lpd2e64e7841r68,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r200,lpd2e64e7841r208,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r210],[42,201684943278,76832359338,710487106718,50815226781,115248539448,14244985923,69107687364,211264519854,626072479798,1764978526758,113666860644,1761607915676,-346702206501,54330591042,19208089824,16756124259]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r169,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r211,lpd2e64e7841r24,lpd2e64e7841r212],[2,9604044918,3658683778,68313580654,48998895818,10053238404,5488025688,17434455114,-2672021694,29700755724,1855316525,2587171002,914670944,14242812398,738121671,31711045830,65641560000]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r213,lpd2e64e7841r211,lpd2e64e7841r214],[10,48020224590,18293418890,1199048271350,1608277071212,1766832300362,27440128440,87172275570,1373392827690,2922009650940,-551781743435,12935855010,4573354720,71214061990,857480368080,51591245961,95801275212]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r42,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r213,lpd2e64e7841r215,lpd2e64e7841r211,lpd2e64e7841r216,lpd2e64e7841r0],[6,28812134754,10976051334,16941483164,16464077064,52303365342,57625494918,220385387172,-43665220425,7761513006,2744012832,42728437194,19208499346,112074620654,2214365013,95801275212,77152553854]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r213,lpd2e64e7841r217,lpd2e64e7841r24,lpd2e64e7841r216,lpd2e64e7841r218,lpd2e64e7841r164],[2,9604044918,3658683778,100334013358,5488025688,17434455114,35044799112,-7173856765,2587171002,914670944,14242812398,33444671466,1424238762,31711045830,33444671466,1476243342,80000006000]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r67,lpd2e64e7841r200,lpd2e64e7841r208,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r211,lpd2e64e7841r91,lpd2e64e7841r219,lpd2e64e7841r84],[2,9604044918,3658683778,68313580654,5237855818,5488025688,3191642716,19208498306,43761040000,73461795724,-14555073475,2587171002,914670944,738121671,-143333114170,11827281596,34868910228]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r169,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r220,lpd2e64e7841r24,lpd2e64e7841r212],[4,19208089836,7317367556,195676894988,157047525316,5344043388,10976051376,34868910228,-20106476808,29876644608,14782458115,5174342004,1829341888,28485624796,1476243342,92946958500,175570420260]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r149,lpd2e64e7841r207,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r221,lpd2e64e7841r222],[2,9604044918,3658683778,74141067244,43392480276,5488025688,17434455114,62459632798,51617002964,142125748794,112828284844,-21936290185,2587171002,914670944,14242812398,20106476808,1476243342]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r72,lpd2e64e7841r97,lpd2e64e7841r149,lpd2e64e7841r207,lpd2e64e7841r200,lpd2e64e7841r159,lpd2e64e7841r209,lpd2e64e7841r73,lpd2e64e7841r153,lpd2e64e7841r105,lpd2e64e7841r221,lpd2e64e7841r222],[2,9604044918,3658683778,43392480276,74141067244,5488025688,17434455114,105852113074,51617002964,142125748794,112828284844,-21936290185,2587171002,914670944,14242812398,20106476808,1476243342]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r72,lpd2e64e7841r67,lpd2e64e7841r174,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r200,lpd2e64e7841r208,lpd2e64e7841r159,lpd2e64e7841r223,lpd2e64e7841r153],[2,9604044918,2587171002,3658683778,49292059008,41663713720,27069855906,5488025688,3191642716,1476243342,11622970076,17545278304,42489108178,8670483392,49841902252,10126343449,914670944]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r42,lpd2e64e7841r102,lpd2e64e7841r72,lpd2e64e7841r67,lpd2e64e7841r174,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r200,lpd2e64e7841r208,lpd2e64e7841r159,lpd2e64e7841r153,lpd2e64e7841r224],[2,9604044918,2587171002,3658683778,49292059008,41663713720,27069855906,5488025688,3191642716,1476243342,11622970076,17545278304,42489108178,8670483392,49841902252,914670944,10126343449]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r225,lpd2e64e7841r194,lpd2e64e7841r226],[12,15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-82615846364,-57624269508,5488025664]⟩]
private theorem lpd2e64e7841k14:FQ.allOk 17 lpd2e64e7841c14=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c15:List FQ.C:=[⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r226],[12,15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-63407756528,19208089836,5488025664]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r81,lpd2e64e7841r146,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r31,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r97,lpd2e64e7841r170,lpd2e64e7841r207,lpd2e64e7841r198,lpd2e64e7841r200,lpd2e64e7841r227,lpd2e64e7841r197,lpd2e64e7841r226],[12,15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,24991576856,57624269508,5488025664]⟩]
private theorem lpd2e64e7841k15:FQ.allOk 17 lpd2e64e7841c15=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c16:List FQ.C:=[⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r73,lpd2e64e7841r177,lpd2e64e7841r228,lpd2e64e7841r179,lpd2e64e7841r229],[4,19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,5174342004,7317367556,13805140215,1829341888,13805140215]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r230,lpd2e64e7841r182,lpd2e64e7841r74,lpd2e64e7841r183,lpd2e64e7841r229],[4,19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,13805140215,5174342004,7317367556,1829341888,13805140215]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r75,lpd2e64e7841r158,lpd2e64e7841r231,lpd2e64e7841r182,lpd2e64e7841r185,lpd2e64e7841r186,lpd2e64e7841r229],[4,19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,13805140215,5174342004,7317367556,1829341888,13805140215]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r63,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r232,lpd2e64e7841r114,lpd2e64e7841r69,lpd2e64e7841r233,lpd2e64e7841r158,lpd2e64e7841r159,lpd2e64e7841r160,lpd2e64e7841r161,lpd2e64e7841r162,lpd2e64e7841r53,lpd2e64e7841r24],[1,4802022459,22565547366,2744012844,738121671,1595821358,260,16722335213,17434455114,260,-14347713530,17522399556,1293585501,1829341889,457335472,16722335733,15855522915]⟩,⟨[lpd2e64e7841r145,lpd2e64e7841r86,lpd2e64e7841r15,lpd2e64e7841r42,lpd2e64e7841r169,lpd2e64e7841r31,lpd2e64e7841r78,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r170,lpd2e64e7841r148,lpd2e64e7841r158,lpd2e64e7841r73,lpd2e64e7841r234,lpd2e64e7841r235,lpd2e64e7841r189,lpd2e64e7841r236,lpd2e64e7841r229],[4,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,19208089836,24015748408,2345253121,2829088883,7317367556,59559613332,1829341888,13805140215]⟩]
private theorem lpd2e64e7841k16:FQ.allOk 18 lpd2e64e7841c16=true:=by decide +kernel
@[reducible] private noncomputable def lpd2e64e7841c17:List FQ.C:=[⟨[lpd2e64e7841r145,lpd2e64e7841r15,lpd2e64e7841r72,lpd2e64e7841r66,lpd2e64e7841r67,lpd2e64e7841r232,lpd2e64e7841r114,lpd2e64e7841r69,lpd2e64e7841r233,lpd2e64e7841r158,lpd2e64e7841r237,lpd2e64e7841r238,lpd2e64e7841r192,lpd2e64e7841r239,lpd2e64e7841r195,lpd2e64e7841r196,lpd2e64e7841r53,lpd2e64e7841r24],[1,22565547366,2744012844,738121671,1595821358,260,16722335213,17434455114,260,-14347713530,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,16722335733,15855522915]⟩]
private theorem lpd2e64e7841k17:FQ.allOk 19 lpd2e64e7841c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x151tr1:Rules53 .a 64 ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.cz h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos ut erz az z0x0 z0x1 d0x0 d1x0
    ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit re ut erz z0x0 z0x1 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez erz z0x0 z0x1 d0x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.q.ha h.cz h.pay.pole.1 un ue ezr z0x0 z0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d3x0 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd2e64e7841k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.pos ut erz az z0x0 z0x1 z0x2 d0x0 d1x0
    ·exact False.elim (FQ.f1 lpd2e64e7841k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha ut ez erz z0x0 z0x1 z0x2 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 z0x1 z0x2 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lpd2e64e7841k4 0 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact False.elim (FQ.f2 lpd2e64e7841k1 0 d1x0 d2x0 d3x0)
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 z0x2 d1x0 d3x0 d4x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ay z0x0 z0x1 z0x2 d1x0 d2x1 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 ve
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 6 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (FQ.f2 lpd2e64e7841k1 1 ya d3x0 d5x1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d1x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ez z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d1x1 d2x0)
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d1x1 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk z0x0 z0x1 z0x2 d0x0 d1x0 d1x2 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk z0x0 z0x1 z0x2 d0x0 d2x1 d4x0
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lpd2e64e7841k4 0 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact False.elim (FQ.f2 lpd2e64e7841k1 0 d1x0 d2x0 d3x0)
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.pay.pos ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ez z0x0 z0x1 z0x2 d1x0 d3x0 d4x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ay z0x0 z0x1 z0x2 d1x0 d2x1 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 ve
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (FQ.f2 lpd2e64e7841k1 1 ya d3x0 d5x1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d1x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ez z0x0 z0x1 z0x2 d1x0 d2x1 d2x2 d2x3
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d1x1 d2x0)
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d1x1 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi uk z0x0 z0x1 z0x2 d0x0 d1x0 d1x2 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos um uk z0x0 z0x1 z0x2 d0x0 d2x1 d4x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd2e64e7841k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 8 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos um ut cm ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd2e64e7841k16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd2e64e7841k16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd2e64e7841k16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 w (0) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd2e64e7841k16 3 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit re ue yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 9 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x5 vr
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd2e64e7841k12 12 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uv uk ur hk g0x0 wax0 wax1 wax2 d1x0 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd2e64e7841k16 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd2e64e7841k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases step53 w (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpd2e64e7841k17 0 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit re ue yn hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·have vr:=hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 10 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d4x5 vr
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 12 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 13 ζ h.q.he.2 h.q.hi h.cz h.pay.pos uv uk ur hk xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 14 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue cm hk xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpd2e64e7841k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpd2e64e7841k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lpd2e64e7841k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpd2e64e7841k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor un av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lpd2e64e7841k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases step53 r (42) with d5x0|d5x0
         ·exact False.elim (FQ.f5 lpd2e64e7841k3 0 h.q.ha hg high.eq d0x1 d1x0 d5x0)
         ·exact False.elim (FQ.f5 lpd2e64e7841k3 1 high.eq g0x0 wax0 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0 d4x0
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 7 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 8 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lpd2e64e7841k5 2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
      ·exact False.elim (FQ.f3 lpd2e64e7841k2 1 h.q.he.2 d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lpd2e64e7841k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k14 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd2e64e7841k15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x151tr1

section ProofsLocalPay72PriceProofA6463x145tr9
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa1d564f858r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa1d564f858r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa1d564f858r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpa1d564f858r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpa1d564f858r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpa1d564f858r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpa1d564f858r6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpa1d564f858r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpa1d564f858r8:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpa1d564f858r9:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpa1d564f858r10:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 64))
private noncomputable def lpa1d564f858r11:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpa1d564f858r12:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpa1d564f858r13:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpa1d564f858r14:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def lpa1d564f858r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa1d564f858r16:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpa1d564f858r17:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpa1d564f858r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpa1d564f858r19:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpa1d564f858r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa1d564f858r21:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lpa1d564f858r22:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpa1d564f858r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def lpa1d564f858r24:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lpa1d564f858r25:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpa1d564f858r26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa1d564f858r27:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpa1d564f858r28:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpa1d564f858r29:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpa1d564f858r30:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpa1d564f858r31:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa1d564f858r32:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa1d564f858r33:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpa1d564f858r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpa1d564f858r35:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpa1d564f858r36:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpa1d564f858r37:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lpa1d564f858r38:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpa1d564f858r39:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpa1d564f858r40:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpa1d564f858r41:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpa1d564f858r42:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa1d564f858r43:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa1d564f858r44:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa1d564f858r45:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpa1d564f858r46:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpa1d564f858r47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpa1d564f858r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpa1d564f858r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpa1d564f858r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lpa1d564f858r51:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lpa1d564f858r52:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpa1d564f858r53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpa1d564f858r54:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lpa1d564f858r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lpa1d564f858r56:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpa1d564f858r57:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpa1d564f858r58:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lpa1d564f858r59:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpa1d564f858r60:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lpa1d564f858r61:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpa1d564f858r62:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpa1d564f858r63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 64))
private noncomputable def lpa1d564f858r64:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lpa1d564f858r65:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpa1d564f858r66:FQ.R:=.le (.v 8) (.k 46)
private noncomputable def lpa1d564f858r67:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa1d564f858r68:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpa1d564f858r69:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lpa1d564f858r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def lpa1d564f858r71:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpa1d564f858r72:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpa1d564f858r73:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def lpa1d564f858r74:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28656829914) (.sub (.v 0) (.v 1))) (.mul (25235834608) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8308083378) (.v 3))) (.mul (15830823148) (.sub (.v 4) (.v 5)))) (.mul (-24138906126) (.v 6))) (.mul (30270926) (.sub (.v 7) (.v 5)))) (.mul (7857908337) (.v 8))) (.mul (547032887) (.v 9))) (.mul (1476703011) (.v 10))) (.mul (3888662032) (.v 11))) (.mul (878322637) (.v 12))) (.mul (486941752) (.v 13))) (.mul (648110337) (.v 14))) (.k 0)
private noncomputable def lpa1d564f858r75:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa1d564f858r76:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpa1d564f858r77:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa1d564f858r78:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa1d564f858r79:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa1d564f858r80:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa1d564f858r81:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa1d564f858r82:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa1d564f858r83:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa1d564f858r84:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa1d564f858r85:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpa1d564f858r86:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa1d564f858r87:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa1d564f858r88:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa1d564f858r89:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpa1d564f858r90:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def lpa1d564f858r91:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpa1d564f858r92:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpa1d564f858r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpa1d564f858r94:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r95:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def lpa1d564f858r96:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa1d564f858r97:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpa1d564f858r98:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa1d564f858r99:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lpa1d564f858r100:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa1d564f858r101:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa1d564f858r102:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa1d564f858r103:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpa1d564f858r104:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa1d564f858r105:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa1d564f858r106:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa1d564f858r107:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa1d564f858r108:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lpa1d564f858r109:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa1d564f858r110:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpa1d564f858r111:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpa1d564f858r112:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa1d564f858r113:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpa1d564f858r114:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa1d564f858r115:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r116:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa1d564f858r117:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa1d564f858r118:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa1d564f858r119:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def lpa1d564f858r120:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpa1d564f858r121:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa1d564f858r122:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpa1d564f858r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def lpa1d564f858r124:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpa1d564f858r125:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpa1d564f858r126:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpa1d564f858r127:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpa1d564f858r128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r129:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpa1d564f858r130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa1d564f858r131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa1d564f858r132:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpa1d564f858r133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa1d564f858r134:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa1d564f858r135:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa1d564f858r136:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa1d564f858r137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa1d564f858r138:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r139:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa1d564f858r140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa1d564f858r141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa1d564f858r142:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa1d564f858r143:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa1d564f858r144:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpa1d564f858r145:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpa1d564f858r146:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpa1d564f858r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r148:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa1d564f858r149:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpa1d564f858r150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r151:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa1d564f858r152:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r153:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpa1d564f858r154:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa1d564f858r155:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa1d564f858r156:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpa1d564f858r157:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa1d564f858r158:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpa1d564f858r159:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpa1d564f858r160:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpa1d564f858r161:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpa1d564f858r162:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28656829914) (.sub (.v 0) (.v 1))) (.mul (25235834608) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8308083378) (.v 3))) (.mul (15830823148) (.sub (.v 4) (.v 5)))) (.mul (-24138906126) (.v 6))) (.mul (30270926) (.sub (.v 7) (.v 5)))) (.mul (7857908337) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (547032887) (.v 9))) (.mul (1476703011) (.v 10))) (.mul (-14695770659) (.v 11))) (.mul (3888662032) (.v 12))) (.mul (878322637) (.v 13))) (.mul (486941752) (.v 14))) (.mul (648110337) (.v 15))) (.k 0)
private noncomputable def lpa1d564f858r163:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpa1d564f858r164:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpa1d564f858r165:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa1d564f858r166:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa1d564f858r167:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r168:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpa1d564f858r169:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpa1d564f858r170:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lpa1d564f858r171:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpa1d564f858r172:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa1d564f858r173:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpa1d564f858r174:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa1d564f858r175:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpa1d564f858r176:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r177:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lpa1d564f858r178:FQ.R:=.le (.mul (15) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpa1d564f858r180:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r181:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa1d564f858r182:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpa1d564f858r183:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def lpa1d564f858r184:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpa1d564f858r185:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpa1d564f858r186:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lpa1d564f858r187:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpa1d564f858r188:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpa1d564f858r189:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpa1d564f858r190:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpa1d564f858r191:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpa1d564f858r192:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def lpa1d564f858r193:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpa1d564f858r194:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa1d564f858r195:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lpa1d564f858r196:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpa1d564f858r197:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpa1d564f858r198:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpa1d564f858r199:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r200:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r201:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpa1d564f858r202:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lpa1d564f858r203:FQ.R:=.le (.mul (7) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r204:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r205:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpa1d564f858r206:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpa1d564f858r207:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpa1d564f858r208:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpa1d564f858r209:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpa1d564f858r210:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpa1d564f858r211:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpa1d564f858r212:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpa1d564f858r213:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpa1d564f858r214:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpa1d564f858r215:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa1d564f858r216:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpa1d564f858r217:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpa1d564f858r218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpa1d564f858r219:FQ.R:=.le (.mul (3) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r220:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpa1d564f858r221:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lpa1d564f858r222:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lpa1d564f858r223:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpa1d564f858r224:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa1d564f858r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpa1d564f858r226:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa1d564f858r227:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpa1d564f858r228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpa1d564f858r229:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpa1d564f858r230:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpa1d564f858r231:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lpa1d564f858r232:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpa1d564f858r233:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r234:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpa1d564f858r235:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa1d564f858r236:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpa1d564f858r237:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpa1d564f858r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r239:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def lpa1d564f858r240:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpa1d564f858r241:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def lpa1d564f858r242:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa1d564f858r243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r244:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpa1d564f858r245:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa1d564f858r246:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpa1d564f858r247:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpa1d564f858r248:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa1d564f858r249:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa1d564f858r250:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpa1d564f858r251:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def lpa1d564f858r252:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpa1d564f858r253:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpa1d564f858r254:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lpa1d564f858r255:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpa1d564f858r256:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lpa1d564f858r257:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lpa1d564f858r258:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lpa1d564f858r259:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpa1d564f858r260:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpa1d564f858c0:List FQ.C:=[⟨[lpa1d564f858r0,lpa1d564f858r1],[1,1]⟩,⟨[lpa1d564f858r1,lpa1d564f858r0],[1,1]⟩,⟨[lpa1d564f858r2,lpa1d564f858r3],[1,1]⟩]
private theorem lpa1d564f858k0:FQ.allOk 1 lpa1d564f858c0=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c1:List FQ.C:=[⟨[lpa1d564f858r1,lpa1d564f858r4,lpa1d564f858r5],[1,2,1]⟩,⟨[lpa1d564f858r6,lpa1d564f858r1,lpa1d564f858r7],[1,1,1]⟩]
private theorem lpa1d564f858k1:FQ.allOk 2 lpa1d564f858c1=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c2:List FQ.C:=[⟨[lpa1d564f858r8,lpa1d564f858r9],[1,1]⟩]
private theorem lpa1d564f858k2:FQ.allOk 3 lpa1d564f858c2=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c3:List FQ.C:=[⟨[lpa1d564f858r10,lpa1d564f858r11,lpa1d564f858r12,lpa1d564f858r13,lpa1d564f858r14],[1,-4,4,4,4]⟩]
private theorem lpa1d564f858k3:FQ.allOk 5 lpa1d564f858c3=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c4:List FQ.C:=[⟨[lpa1d564f858r15,lpa1d564f858r16,lpa1d564f858r17,lpa1d564f858r18,lpa1d564f858r19],[4,4,4,1,4]⟩,⟨[lpa1d564f858r20,lpa1d564f858r21,lpa1d564f858r22,lpa1d564f858r23,lpa1d564f858r24,lpa1d564f858r11,lpa1d564f858r25],[10,12,-6,1,10,-6,2]⟩,⟨[lpa1d564f858r20,lpa1d564f858r26,lpa1d564f858r27,lpa1d564f858r28,lpa1d564f858r29,lpa1d564f858r30],[2,1,1,1,-3,1]⟩]
private theorem lpa1d564f858k4:FQ.allOk 6 lpa1d564f858c4=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c5:List FQ.C:=[⟨[lpa1d564f858r15,lpa1d564f858r31,lpa1d564f858r32,lpa1d564f858r33,lpa1d564f858r34,lpa1d564f858r35,lpa1d564f858r36,lpa1d564f858r37],[3,3,5,6,1,-1,1,9]⟩,⟨[lpa1d564f858r20,lpa1d564f858r38,lpa1d564f858r33,lpa1d564f858r39,lpa1d564f858r40,lpa1d564f858r41,lpa1d564f858r42,lpa1d564f858r30],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpa1d564f858k5:FQ.allOk 7 lpa1d564f858c5=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c6:List FQ.C:=[⟨[lpa1d564f858r15,lpa1d564f858r31,lpa1d564f858r32,lpa1d564f858r43,lpa1d564f858r44,lpa1d564f858r45,lpa1d564f858r46,lpa1d564f858r47,lpa1d564f858r48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa1d564f858r15,lpa1d564f858r31,lpa1d564f858r32,lpa1d564f858r43,lpa1d564f858r44,lpa1d564f858r45,lpa1d564f858r46,lpa1d564f858r47,lpa1d564f858r49],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa1d564f858r15,lpa1d564f858r31,lpa1d564f858r32,lpa1d564f858r43,lpa1d564f858r44,lpa1d564f858r45,lpa1d564f858r47,lpa1d564f858r50,lpa1d564f858r51],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lpa1d564f858r20,lpa1d564f858r52,lpa1d564f858r53,lpa1d564f858r54,lpa1d564f858r55,lpa1d564f858r56,lpa1d564f858r57,lpa1d564f858r58],[14,4,12,8,-3,6,6,12]⟩]
private theorem lpa1d564f858k6:FQ.allOk 8 lpa1d564f858c6=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c7:List FQ.C:=[⟨[lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r59,lpa1d564f858r60,lpa1d564f858r61,lpa1d564f858r62,lpa1d564f858r63,lpa1d564f858r64,lpa1d564f858r65,lpa1d564f858r66],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[lpa1d564f858r20,lpa1d564f858r26,lpa1d564f858r67,lpa1d564f858r68,lpa1d564f858r69,lpa1d564f858r70,lpa1d564f858r71,lpa1d564f858r72,lpa1d564f858r41,lpa1d564f858r73],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpa1d564f858k7:FQ.allOk 9 lpa1d564f858c7=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c8:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r76,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r82,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r85,lpa1d564f858r86,lpa1d564f858r87,lpa1d564f858r88],[1,7857908337,12819114530,400,3420995306,3888662032,547032887,1476703011,11722186448,4138907626,11722186448,8277812052,-8308082978,878322637,486941752,648110337]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r76,lpa1d564f858r77,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r82,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r85,lpa1d564f858r86,lpa1d564f858r87,lpa1d564f858r89,lpa1d564f858r90],[1,7857908337,12819114530,400,3420995306,547032887,1476703011,11722186448,4138907626,11722186448,8277812052,-8308082978,878322637,486941752,3888662032,648110337]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r15,lpa1d564f858r76,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r98,lpa1d564f858r99],[2,15715816674,1756645274,33916044312,16555624904,6841990612,7777324064,1094065774,15861094074,-15135463,973883504,1296220674,79999994000,12907688052,48277812252,16555624104]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r15,lpa1d564f858r76,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r98,lpa1d564f858r57],[2,15715816674,1756645274,50471668416,800,6841990612,7777324064,1094065774,15861094074,-4154041489,973883504,1296220674,79999994000,12907688052,48277812252,16555624104]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r32,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r103],[1,7857908337,878322637,16587376251,15829345927,8648457957,12069453263,3888662032,547032887,7930547037,7551529875,3957705787,486941752,648110337,6453844026,27930547337]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r104,lpa1d564f858r98,lpa1d564f858r105],[6,47147450022,5269935822,33111247408,118303757840,3970346932,16555624904,23331972192,3282197322,-4184312615,2921650512,3888662022,173777482384,77446128312,111722189348,8860218066]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r106,lpa1d564f858r107,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r98,lpa1d564f858r108],[2,15715816674,1756645274,16555624104,33916044312,6841990612,7777324064,1094065774,15166563244,16555624904,-15135463,973883504,1296220674,79999994000,31722188148,2953406022]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r42,lpa1d564f858r109,lpa1d564f858r104,lpa1d564f858r110,lpa1d564f858r111],[1,7857908337,878322637,25235834608,3420995306,3888662032,547032887,1476703011,3957705787,486941752,648110337,39999997000,12069453263,15861094074,24138906126,27930547337]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r42,lpa1d564f858r104,lpa1d564f858r113,lpa1d564f858r114],[2,15715816674,1756645274,800,50471669216,6841990612,7777324064,1094065774,2953406022,-4154041689,973883504,1296220674,79999994000,31722188148,16555624904,48277813052]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r107,lpa1d564f858r102,lpa1d564f858r117,lpa1d564f858r118,lpa1d564f858r93,lpa1d564f858r89,lpa1d564f858r90],[3,23573725011,2634967911,1460825256,75707502624,10262985918,1641098661,4430109033,25120842074,13602222082,72416718378,11231215274,47583282222,11873117361,11665986096,1944331011]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r107,lpa1d564f858r102,lpa1d564f858r117,lpa1d564f858r118,lpa1d564f858r119,lpa1d564f858r120],[3,23573725011,2634967911,1460825256,75707502624,10262985918,11665986096,1641098661,4430109033,25120842074,13602222082,72416718378,11231215274,47583282222,11873117361,1944331011]⟩]
private theorem lpa1d564f858k8:FQ.allOk 15 lpa1d564f858c8=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c9:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r122,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r124],[2,15715816674,1756645274,973883504,142749847466,918444138158,648111000870,6841990612,7777324064,1094065774,15861094074,175166565644,15861094074,-35876229837,1296220674,12907688052,15861094074]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r116,lpa1d564f858r102,lpa1d564f858r83,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r126,lpa1d564f858r127],[6,47147450022,5269935822,2921650512,27785572786,20525971836,23331972192,98899834542,8860218066,67814900894,38292282890,77018516662,62344591224,-52230488095,3888662022,1094065774,115310821152]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r128,lpa1d564f858r129],[2,15715816674,1756645274,973883504,24616480715,5318,49377605324,6841990612,7777324064,2953406022,9840872668,20781530408,49377598124,-9624370559,1296220674,547032887,5470328870]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r130],[2,15715816674,1756645274,973883504,38292302890,32966613396,5470323552,6841990612,7777324064,5470328870,6020221406,9840872668,49377598124,-9624370559,1296220674,3066815384,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r102,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r131],[2,15715816674,1756645274,973883504,21881310962,22025955656,6841990612,7777324064,5470328870,2953406022,9840872668,5470323552,20781530408,27496282644,-9624370559,1296220674,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r132,lpa1d564f858r133],[2,15715816674,1756645274,973883504,30086804267,16555626786,6841990612,7777324064,3285056971,5470323552,12576037103,32966611514,-9624370559,1296220674,331650949,8205493305,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r102,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r134],[12,94294900044,10539871644,5843301024,142228523512,132155733936,41051943672,46663944384,21881315480,17720436132,59045236008,32821941312,124689182448,164977695864,-57746223354,7777324044,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r102,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r135],[24,188589800088,21079743288,11686602048,328219677984,351836729792,82103887344,93327888768,21881315480,35440872264,118090472016,65643882624,249378364896,373718022688,-115492446708,15554648088,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r32,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r137,lpa1d564f858r129],[2,15715816674,1756645274,973883504,28451430222,5318,7814544508,20781530408,6841990612,7777324064,15861094074,49377598124,-9624370559,1296220674,12907688052,547032887,5470328870]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r130],[2,15715816674,1756645274,973883504,33921753774,13284868060,9840872668,6841990612,7777324064,5470328870,15861094074,5470323552,49377598124,-9624370559,1296220674,12907688052,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r131],[2,15715816674,1756645274,973883504,1099780554,20781530408,6841990612,7777324064,5470328870,15861094074,5470323552,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r132,lpa1d564f858r138,lpa1d564f858r139,lpa1d564f858r96,lpa1d564f858r133],[10,78579083370,8783226370,4869417520,131259229915,34209953060,38886620320,79305470370,137481439810,-48121852795,6481103370,64538440260,39885,1367580888,28690539660,125037090380,1367583547]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r134],[12,94294900044,10539871644,5843301024,17539341064,124689182448,41051943672,46663944384,21881315480,95166564444,32821941312,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r135],[24,188589800088,21079743288,11686602048,78841313088,249378364896,82103887344,93327888768,21881315480,190333128888,65643882624,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r139,lpa1d564f858r96,lpa1d564f858r140,lpa1d564f858r129],[2,15715816674,1756645274,973883504,5318,31722188148,6841990612,7777324064,15861094074,27496282644,-9624370559,1296220674,12907688052,4370542998,25007428712,547032887,5470328870]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r138,lpa1d564f858r139,lpa1d564f858r96,lpa1d564f858r141],[4,31431633348,3513290548,1947767008,10636,52503718556,13683981224,15554648128,31722188148,54992565288,-19248741118,2592441348,25815376104,547032887,11476250431,50014857424,547032887]⟩]
private theorem lpa1d564f858k9:FQ.allOk 16 lpa1d564f858c9=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c10:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r138,lpa1d564f858r139,lpa1d564f858r96,lpa1d564f858r142,lpa1d564f858r129],[260,2043056167620,228363885620,126604855520,4014476818240,889458779560,1011052128320,2061942229620,3355704227080,-1251168172670,168508687620,1677999446760,5470312916,704927721300,3688590765840,10940660399,601735803440]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r138,lpa1d564f858r139,lpa1d564f858r96,lpa1d564f858r143,lpa1d564f858r129],[560,4400428668720,491860676720,272687381120,8444584031920,1915757371360,2177650737920,4441106340720,7698960629360,-2694823756520,362941788720,3614152654560,21881283572,1333156223740,7002077061280,10940660399,1094064923120]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r138,lpa1d564f858r139,lpa1d564f858r42,lpa1d564f858r144,lpa1d564f858r104,lpa1d564f858r145,lpa1d564f858r57],[2,15715816674,1756645274,973883504,27496287962,6841990612,7777324064,2953406022,-9624370559,1296220674,547032887,45542647817,79999994000,16410986610,31722188148,70159128532,5614967164]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r146,lpa1d564f858r137],[2,15715816674,1756645274,973883504,38292302890,5318,27496289844,6841990612,7777324064,6020221406,9840872668,49377598124,-9624370559,1296220674,3066815384,5470328870,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r146,lpa1d564f858r140],[2,15715816674,1756645274,973883504,8133171358,5318,8277816052,6841990612,7777324064,3357379718,12503714356,27496282644,-9624370559,1296220674,403973696,5470328870,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r138,lpa1d564f858r141],[4,31431633348,3513290548,1947767008,41027468125,10636,54992579688,13683981224,15554648128,5906812044,41563060816,52503718556,54992565288,-19248741118,2592441348,547032887,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r138,lpa1d564f858r146,lpa1d564f858r142],[260,2043056167620,228363885620,126604855520,1139367661620,966709828440,889458779560,1011052128320,166295936160,217646846700,1844295382920,3355704227080,-1251168172670,168508687620,5470312916,601735803440,10940660399]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r132,lpa1d564f858r146,lpa1d564f858r143],[24,188589800088,21079743288,11686602048,119479371776,77452572868,82103887344,93327888768,40288620432,150044508456,329955455544,-115492446708,15554648088,4847748168,21881283572,65643882624,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r132,lpa1d564f858r147],[2,15715816674,1756645274,973883504,800,16555626786,5470323552,6841990612,7777324064,3285056971,12576037103,32966611514,-9624370559,1296220674,331650949,8205493305,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r149,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r137,lpa1d564f858r129],[2,15715816674,1756645274,973883504,5318,6841990612,7777324064,20781530408,15861094074,144637494,49232960630,-9624370559,1296220674,12907688052,90651376752,547032887,5470328870]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r130],[2,15715816674,1756645274,973883504,43762626442,13284868060,6841990612,7777324064,5470328870,9840872668,15861094074,5470323552,49377598124,-9624370559,1296220674,12907688052,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r131],[2,15715816674,1756645274,973883504,21881310962,6841990612,7777324064,5470328870,20781530408,15861094074,5470323552,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r150,lpa1d564f858r96,lpa1d564f858r133],[22,172873983414,19323098014,10712718544,314543860327,75261896732,85550564704,228596834488,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r134],[12,94294900044,10539871644,5843301024,142228523512,41051943672,46663944384,21881315480,124689182448,95166564444,32821941312,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r135],[24,188589800088,21079743288,11686602048,328219677984,82103887344,93327888768,21881315480,249378364896,190333128888,65643882624,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r82,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r140,lpa1d564f858r129],[2,15715816674,1756645274,973883504,27351645150,6841990612,7777324064,4370537680,15861091415,5318,27496282644,-9624370559,1296220674,12907685393,25007428712,547032887,5470328870]⟩]
private theorem lpa1d564f858k10:FQ.allOk 16 lpa1d564f858c10=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c11:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r150,lpa1d564f858r96,lpa1d564f858r133],[22,172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r150,lpa1d564f858r96,lpa1d564f858r141],[22,172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r150,lpa1d564f858r96,lpa1d564f858r142,lpa1d564f858r129],[500,3928954168500,439161318500,243470876000,6591745876780,1710497653000,1944331016000,1229392242900,3965273518500,6436445627720,-2406092639750,324055168500,3226922013000,5470312916,7127107244560,21881318139,1312877758840]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r150,lpa1d564f858r96,lpa1d564f858r143,lpa1d564f858r129],[1040,8172224670480,913455542480,506419422080,14113447677460,3557835118240,4044208513280,1944458957340,8247768918480,14298069740240,-5004672690680,674034750480,6711997787040,21881283572,13003857399520,21881318139,2625755411320]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r113,lpa1d564f858r137],[2,15715816674,1756645274,973883504,43907274572,38292302890,6841990612,7777324064,5470328870,20926167902,15861094074,-9624370559,1296220674,12907688052,90940651740,49377598124,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r113,lpa1d564f858r140],[2,15715816674,1756645274,973883504,22025959092,16410987410,6841990612,7777324064,5470328870,31866825642,15861094074,-9624370559,1296220674,12907688052,79999994000,27496282644,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r151,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r113,lpa1d564f858r141],[2,15715816674,1756645274,973883504,16410987410,27496287962,16410986610,6841990612,7777324064,37337155312,15861094074,-9624370559,1296220674,12907688052,79999994000,49377598124,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r113,lpa1d564f858r142],[12,94294900044,10539871644,5843301024,109406582200,132155754552,41051943672,46663944384,21881315480,289666878312,95166564444,-57746223354,7777324044,77446128312,479999964000,164977695864,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r82,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r113,lpa1d564f858r143],[24,188589800088,21079743288,11686602048,262575795360,82103887344,93327888768,21881315480,52446452160,36296058856,308074140064,-115492446708,15554648088,855186592,959999928000,373718022688,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r126,lpa1d564f858r150,lpa1d564f858r42,lpa1d564f858r144,lpa1d564f858r104,lpa1d564f858r110,lpa1d564f858r145],[150,1178686250550,131748395550,73041262800,1818226372410,513149295900,583299304800,221505451650,-681161921135,97216550550,8133174158,28827705288,5999999550000,2184218810670,2379164111100,3436031521670,5927052401940]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r130],[2,15715816674,1756645274,973883504,28451430222,13284868060,5470323552,9840872668,6841990612,7777324064,5470328870,15861094074,49377598124,-9624370559,1296220674,12907688052,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r131],[2,15715816674,1756645274,973883504,5470323552,16410987410,6841990612,7777324064,5470328870,4370542998,15861094074,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r152,lpa1d564f858r96,lpa1d564f858r133],[20,157158166740,17566452740,9738835040,309073535975,68419906120,77773240640,207815304080,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r134],[12,94294900044,10539871644,5843301024,32821941312,109406582200,41051943672,46663944384,21881315480,15282600248,95166564444,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r125,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r96,lpa1d564f858r135],[24,188589800088,21079743288,11686602048,13197430464,65643882624,249378364896,82103887344,93327888768,21881315480,190333128888,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r152,lpa1d564f858r96,lpa1d564f858r133],[20,157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209]⟩]
private theorem lpa1d564f858k11:FQ.allOk 16 lpa1d564f858c11=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c12:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r102,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r152,lpa1d564f858r96,lpa1d564f858r141],[20,157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r152,lpa1d564f858r96,lpa1d564f858r142,lpa1d564f858r129],[380,2986005168060,333762602060,185037865760,5060053745180,1299978216280,1477691572160,967159982100,3013607874060,4896074927400,-1828630406210,246281928060,2452460729880,5470312916,5407849005200,16410989269,1039361474880]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r148,lpa1d564f858r92,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r97,lpa1d564f858r152,lpa1d564f858r96,lpa1d564f858r143,lpa1d564f858r129],[800,6286326669600,702658109600,389553401600,11050063414260,2736796244800,3110929625600,1638807590540,6344437629600,10998515184800,-3849748223600,518488269600,5163075220800,21881283572,10002967230400,16410989269,2188129420800]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r80,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r126,lpa1d564f858r152,lpa1d564f858r42,lpa1d564f858r144,lpa1d564f858r104,lpa1d564f858r110,lpa1d564f858r145],[10,78579083370,8783226370,4869417520,130824326590,34209953060,38886620320,14767030110,-47012333925,6481103370,221903774,2402308774,399999970000,164833057570,158610940740,228267998520,433573767180]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r32,lpa1d564f858r151,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r153,lpa1d564f858r82,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r95,lpa1d564f858r154],[4,31431633348,3513290548,1947767008,72854493928,6068367731,135726646340,8094943592,13683981224,15554648128,711428537,13451857670,17612744258,130250572912,-24497970562,2592441348,1476703011]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r153,lpa1d564f858r155,lpa1d564f858r156,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r123,lpa1d564f858r89,lpa1d564f858r90],[16,125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,5799120170,5799120170,984468674,124096884381,261102561712,-54675260592,62218592512,10369765392]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r115,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r121,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r153,lpa1d564f858r155,lpa1d564f858r156,lpa1d564f858r83,lpa1d564f858r84,lpa1d564f858r157,lpa1d564f858r90],[16,125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,62218592512,5799120170,5799120170,984468674,124096884381,261102561712,54675260592,10369765392]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r158,lpa1d564f858r132],[6,47147450022,5269935822,144833436756,118303757840,3970346932,16555624904,23331972192,3282197322,47583282222,51676782059,2921650512,3888662022,173777482384,38723064156,223444378696,111722189348]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r158,lpa1d564f858r132,lpa1d564f858r138],[12,94294900044,10539871644,273255886902,73873948800,2999963876,44051907548,46663944384,95166564444,106088728553,5843301024,7777324044,303792333808,77446128312,567235992532,234385036436,3282197322]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r158,lpa1d564f858r132,lpa1d564f858r150],[2,15715816674,1756645274,45542647817,6841995930,2323436936,9165427548,7777324064,15861094074,20872479933,973883504,1296220674,43338283808,12907688052,103656546872,29946957956,547032887]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r26,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r78,lpa1d564f858r92,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r158,lpa1d564f858r132,lpa1d564f858r152],[12,94294900044,10539871644,273255886902,33111281716,8230002360,65933223028,46663944384,95166564444,127970044033,5843301024,7777324044,216267071888,77446128312,610998623492,190622405476,3282197322]⟩,⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r107,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r154,lpa1d564f858r159,lpa1d564f858r160,lpa1d564f858r98,lpa1d564f858r161],[2,15715816674,1756645274,32966610714,20787255024,6841990612,7777324064,82199571344,5455193407,973883504,1296220674,79999994000,1094065774,61418040936,5470328870,9840872668,1422857074]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r164,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r166,lpa1d564f858r167,lpa1d564f858r168],[6,5269935822,2921650512,101748132456,3970346932,16555624904,23331972192,3282197322,582395054,8277823012,78610918420,47147450022,182417204764,95166563964,4184312615,3888662022,111722189348]⟩,⟨[lpa1d564f858r162,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r164,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r169,lpa1d564f858r170,lpa1d564f858r171,lpa1d564f858r87,lpa1d564f858r167],[6,2921650512,214635111912,3970346932,16555624904,23331972192,3282197322,8860218066,77446128312,47147450022,69530225308,96331354072,110557399240,1164790108,-4184312615,5269935822,3888662022]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r107,lpa1d564f858r172,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r174,lpa1d564f858r175,lpa1d564f858r176,lpa1d564f858r177,lpa1d564f858r178],[1,7857908337,29027475339,1760,3420995306,3888662032,547032887,1476703011,8277812452,3791640811,15861093994,-30270926,12069451503,14695770659,878322637,486941752,648110337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r165,lpa1d564f858r175,lpa1d564f858r179,lpa1d564f858r88,lpa1d564f858r180,lpa1d564f858r181,lpa1d564f858r104],[6,47147450022,5269935822,33111270928,292081240224,3970346932,16555624904,23331972192,3282197322,8860218066,173777482384,88174623954,-4184312615,2921650512,3888662022,111722189348,95166564444]⟩]
private theorem lpa1d564f858k12:FQ.allOk 16 lpa1d564f858c12=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c13:List FQ.C:=[⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r116,lpa1d564f858r175,lpa1d564f858r179,lpa1d564f858r88,lpa1d564f858r180,lpa1d564f858r159,lpa1d564f858r182,lpa1d564f858r183],[6,47147450022,5269935822,95166563964,118303757840,3970346932,16555624904,23331972192,3282197322,173777482384,88174623954,-4184312615,2921650512,3888662022,78610917940,8860218066,111722189348]⟩]
private theorem lpa1d564f858k13:FQ.allOk 16 lpa1d564f858c13=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c14:List FQ.C:=[⟨[lpa1d564f858r74,lpa1d564f858r75,lpa1d564f858r91,lpa1d564f858r100,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r78,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r184,lpa1d564f858r93,lpa1d564f858r94,lpa1d564f858r95,lpa1d564f858r96,lpa1d564f858r97,lpa1d564f858r127,lpa1d564f858r185,lpa1d564f858r186],[2,15715816674,1756645274,48277812252,50471669216,6841990612,7777324064,1094065774,15861094074,16555624904,-8292947915,973883504,1296220674,79999994000,12907688052,16555624904,16555624904,64833437956]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r121,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r187,lpa1d564f858r116,lpa1d564f858r188,lpa1d564f858r107,lpa1d564f858r164,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r189,lpa1d564f858r168],[2,1756645274,973883504,66648900345,33308003787,6841990612,7777324064,1078930311,2953406022,15135463,14939531299,15135463,16737250460,15715816674,49647567948,31737323451,1296220674,31661646296]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r164,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r190,lpa1d564f858r189,lpa1d564f858r191],[10,8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,78579083370,155065755476,28944028828,11646510533,6481103370,111722189348]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r164,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r192,lpa1d564f858r167,lpa1d564f858r191],[10,8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,78579083370,155065755476,28944028828,11646510533,6481103370,111722189348]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r121,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r80,lpa1d564f858r187,lpa1d564f858r116,lpa1d564f858r188,lpa1d564f858r164,lpa1d564f858r165,lpa1d564f858r169,lpa1d564f858r170,lpa1d564f858r193,lpa1d564f858r194,lpa1d564f858r167],[2,1756645274,973883504,67021567622,3979483230,6841990612,7777324064,2953406022,1094065774,28439990826,1094065774,15715816674,46486454170,13675724644,13670200408,29684414192,6342173237,1296220674]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r87,lpa1d564f858r195,lpa1d564f858r196,lpa1d564f858r180,lpa1d564f858r197],[3,23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,2634967911,1460825256,27930547337,1944331011,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r198,lpa1d564f858r199,lpa1d564f858r88,lpa1d564f858r200,lpa1d564f858r197],[3,23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,27930547337,2634967911,1460825256,1944331011,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r201,lpa1d564f858r199,lpa1d564f858r202,lpa1d564f858r203,lpa1d564f858r197],[3,23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,27930547337,2634967911,1460825256,1944331011,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r92,lpa1d564f858r116,lpa1d564f858r164,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r204,lpa1d564f858r205,lpa1d564f858r206,lpa1d564f858r207,lpa1d564f858r197,lpa1d564f858r208],[3,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,23573725011,47583281982,-8368625230,2634967911,1460825256,11424233790,1944331011,27930547337,19946092148]⟩,⟨[lpa1d564f858r162,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r107,lpa1d564f858r172,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r174,lpa1d564f858r205,lpa1d564f858r206,lpa1d564f858r207,lpa1d564f858r209,lpa1d564f858r210,lpa1d564f858r211],[1,29027475339,1760,3420995306,3888662032,547032887,1476703011,8277812452,3791640811,15861093994,-30270926,12069451503,486941752,3808077930,648110337,878322637,1783162426,-7857908337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r15,lpa1d564f858r136,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r107,lpa1d564f858r172,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r174,lpa1d564f858r205,lpa1d564f858r207,lpa1d564f858r209,lpa1d564f858r210,lpa1d564f858r212,lpa1d564f858r213],[1,29027475339,1760,3420995306,3888662032,547032887,1476703011,8277812452,3791640811,15861093994,-30270926,12069451503,486941752,648110337,878322637,1783162426,-1188775151,2619302779]⟩,⟨[lpa1d564f858r162,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r107,lpa1d564f858r82,lpa1d564f858r164,lpa1d564f858r165,lpa1d564f858r173,lpa1d564f858r205,lpa1d564f858r207,lpa1d564f858r209,lpa1d564f858r210,lpa1d564f858r214],[5,172373389682,8827167598,8277808932,19443310160,2735164435,7383515055,24833444396,16555635464,87583279302,20249152035,166888749272,-8429163562,2434708760,3240551685,4391613185,8915812130,19040389650]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r32,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r215,lpa1d564f858r216,lpa1d564f858r171,lpa1d564f858r87,lpa1d564f858r167],[6,47147450022,2921650512,303411179358,68509875980,89035847816,23331972192,3282197322,8860218066,181137053946,92101206130,96027788306,95166563964,125339462606,-92101206130,32055798841,5269935822,3888662022]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r216,lpa1d564f858r217,lpa1d564f858r200],[10,78579083370,8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,-111722189348,11646510533,6481103370]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r216,lpa1d564f858r218,lpa1d564f858r87,lpa1d564f858r195,lpa1d564f858r219],[10,78579083370,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,-111722189348,11646510533,8783226370,4869417520,6481103370]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r92,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r220,lpa1d564f858r216,lpa1d564f858r179,lpa1d564f858r88,lpa1d564f858r180,lpa1d564f858r221,lpa1d564f858r222,lpa1d564f858r96],[2,15715816674,1756645274,6992159284,18318759660,7777324064,1094065774,2953406022,8605125368,12979459690,12580375136,-21185500504,2136145879,973883504,1296220674,44302563124,46234125400,21073368088]⟩]
private theorem lpa1d564f858k14:FQ.allOk 17 lpa1d564f858c14=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c15:List FQ.C:=[⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r187,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r224,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r226],[4,31431633348,1947767008,28169642380,95951892917,13683981224,15554648128,711428537,16225782062,84562505986,41192828798,115447647924,14802924988,124907063292,-24497970562,3513290548,2592441348,1476703011]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r227,lpa1d564f858r228,lpa1d564f858r229,lpa1d564f858r96,lpa1d564f858r230,lpa1d564f858r231],[2,15715816674,973883504,6841990612,7777324064,15861094074,25235834608,79863210534,-12633052767,1756645274,1296220674,12907688052,25235834608,82193857204,139151879960,54764159392,1094065774,33916044312]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r232,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r233,lpa1d564f858r228,lpa1d564f858r229,lpa1d564f858r96,lpa1d564f858r234],[2,15715816674,973883504,27496287962,5530870722,6841990612,7777324064,15861094074,-60541852,29270457614,1756645274,1296220674,12907688052,547032887,31722187988,41441976952,79999994000,38497482236]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r233,lpa1d564f858r235,lpa1d564f858r96,lpa1d564f858r236],[2,15715816674,973883504,118436941424,27496287962,6841990612,7777324064,15861094074,38436940384,106265422086,-9624370559,1756645274,1296220674,12907688052,547032887,86714753436,79999994000,32966611514]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r165,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r237,lpa1d564f858r235,lpa1d564f858r96,lpa1d564f858r238,lpa1d564f858r239],[62,487190316894,30190388624,212101708972,241097045984,491693916294,827615206696,1680562752912,4272263286682,-698355519119,54456003494,40182840894,400138329612,1110982526152,955209905220,1652384607304,56958022676,80000006358]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r237,lpa1d564f858r235,lpa1d564f858r96,lpa1d564f858r240,lpa1d564f858r241],[2,15715816674,973883504,30333126328,50471669216,6841990612,7777324064,15861094074,29391541318,-4154041689,1756645274,1296220674,12907688052,16555624904,15166563244,79999994000,16555624904,1094065774]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r237,lpa1d564f858r235,lpa1d564f858r96,lpa1d564f858r242,lpa1d564f858r243],[6,47147450022,2921650512,187496300678,20525971836,23331972192,47583282222,65860903881,219896431716,-28873111677,5269935822,3888662022,38723064156,101953635667,111794508495,292503700396,19681745176,1641098661]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r80,lpa1d564f858r165,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r233,lpa1d564f858r235,lpa1d564f858r42,lpa1d564f858r244,lpa1d564f858r104],[2,15715816674,973883504,145933229386,6841990612,7777324064,2953406022,118436941424,38436940384,106265422086,-9624370559,1756645274,1296220674,547032887,86714753436,-38436947424,32966611514,31722188148]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r15,lpa1d564f858r232,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r242,lpa1d564f858r245,lpa1d564f858r96,lpa1d564f858r234],[8,62863266696,3895534016,236873903800,9840872828,27367962448,31109296256,63444376296,-51403933324,14758298624,28651535473,7026581096,5184882696,51630752208,19681745016,2188131548,383444351976,268596070836]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r32,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r92,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r175,lpa1d564f858r225,lpa1d564f858r87,lpa1d564f858r167,lpa1d564f858r97,lpa1d564f858r246,lpa1d564f858r247],[6,47147450022,2921650512,134703305374,32388063984,20525971836,23331972192,47583282222,272388045984,118292303290,308943305256,232892021306,-45284098287,5269935822,3888662022,38723064156,62344591224,3282197322]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r187,lpa1d564f858r92,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r224,lpa1d564f858r175,lpa1d564f858r248,lpa1d564f858r167],[2,15715816674,1756645274,973883504,19007164560,1459801612,6841990612,7777324064,1094065774,2953406022,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,6342173237,1296220674]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r77,lpa1d564f858r86,lpa1d564f858r187,lpa1d564f858r92,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r224,lpa1d564f858r175,lpa1d564f858r167,lpa1d564f858r249],[2,15715816674,1756645274,973883504,19007164560,1459801612,6841990612,7777324064,1094065774,2953406022,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,1296220674,6342173237]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r250,lpa1d564f858r211,lpa1d564f858r251],[6,5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,-55770619580,-47147450022,3888662022]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r212,lpa1d564f858r213,lpa1d564f858r251],[6,5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,-40054802906,15715816674,3888662022]⟩,⟨[lpa1d564f858r162,lpa1d564f858r94,lpa1d564f858r163,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r165,lpa1d564f858r223,lpa1d564f858r216,lpa1d564f858r252,lpa1d564f858r214,lpa1d564f858r251],[6,5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,8623169558,47147450022,3888662022]⟩]
private theorem lpa1d564f858k15:FQ.allOk 17 lpa1d564f858c15=true:=by decide +kernel
@[reducible] private noncomputable def lpa1d564f858c16:List FQ.C:=[⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r253,lpa1d564f858r87,lpa1d564f858r195,lpa1d564f858r254,lpa1d564f858r180,lpa1d564f858r255],[10,78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,8783226370,4869417520,27930547337,6481103370,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r253,lpa1d564f858r256,lpa1d564f858r199,lpa1d564f858r88,lpa1d564f858r200,lpa1d564f858r255],[10,78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,27930547337,8783226370,4869417520,6481103370,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r75,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r81,lpa1d564f858r188,lpa1d564f858r89,lpa1d564f858r165,lpa1d564f858r253,lpa1d564f858r257,lpa1d564f858r199,lpa1d564f858r202,lpa1d564f858r203,lpa1d564f858r255],[10,78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,27930547337,8783226370,4869417520,6481103370,27930547337]⟩,⟨[lpa1d564f858r162,lpa1d564f858r112,lpa1d564f858r15,lpa1d564f858r232,lpa1d564f858r26,lpa1d564f858r101,lpa1d564f858r86,lpa1d564f858r79,lpa1d564f858r80,lpa1d564f858r188,lpa1d564f858r172,lpa1d564f858r164,lpa1d564f858r165,lpa1d564f858r253,lpa1d564f858r258,lpa1d564f858r259,lpa1d564f858r206,lpa1d564f858r260,lpa1d564f858r255],[1,5795044532,18921995534,5943662986,733046383,4154041689,3888662032,547032887,1476703011,4702277266,877131138,7857908337,10066049462,2153875879,878322637,486941752,14454018182,648110337,2661485063]⟩]
private theorem lpa1d564f858k16:FQ.allOk 18 lpa1d564f858c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x145tr9:Rules53 .a 64 ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 0 ζ h.q.hc h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 1 ζ h.q.hc h.q.hi h.q.hK h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x0 d1x0
    ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ez ezr erz z0x0 z0x1 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d3x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d2x2 d2x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d2x3 d3x0 d4x0 d4x1 d4x5 vr vw
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d2x2 d2x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut erz hz.hw z0x0 z0x1 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d3x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz re ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d3x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz z0x0 z0x1 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d6x0
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit re ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit re ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz re ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit re ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ue z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d2x3 d3x0 d3x1 d3x5 ve vr
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz re ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa1d564f858k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d3x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d2x3 d3x0 d3x1 d3x5 ve vr
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa1d564f858k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ue ezr erz z0x0 z0x1 d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av rb ezr erz z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpa1d564f858k4 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 10 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.bi h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa1d564f858k0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpa1d564f858k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpa1d564f858k1 0 d1x0 d3x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpa1d564f858k4 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x0 z0x1 z0x2 d0x0 d4x0 d5x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpa1d564f858k3 0 z0x0 d0x0 ve d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x5 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa1d564f858k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 12 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 13 ζ h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 4 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa1d564f858k16 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa1d564f858k16 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 6 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa1d564f858k16 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 7 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 14 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa1d564f858k16 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 8 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa1d564f858k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 9 ζ h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 uk ur ie hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 10 ζ h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 uk ur ie hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 11 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uk ue cm ie hk xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpa1d564f858k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpa1d564f858k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lpa1d564f858k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k14 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (FQ.f6 lpa1d564f858k4 1 h.q.he.2 hg high.eq wax0 d0x0 d2x1 d2x3)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 r (46) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpa1d564f858k7 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d0x0 d1x2 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa1d564f858k13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos uv g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpa1d564f858k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpa1d564f858k5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lpa1d564f858k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d4x0)
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 1 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 2 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lpa1d564f858k5 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lpa1d564f858k0 0 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpa1d564f858k1 1 ay d3x1 d4x0)
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 4 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 7 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpa1d564f858k6 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 8 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lpa1d564f858k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa1d564f858k15 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x145tr9

section ProofsLocalPay71PriceProofA6463x183
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp3202b11324r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp3202b11324r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp3202b11324r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp3202b11324r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp3202b11324r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp3202b11324r5:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp3202b11324r6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp3202b11324r7:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp3202b11324r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp3202b11324r9:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp3202b11324r10:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp3202b11324r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp3202b11324r12:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp3202b11324r13:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp3202b11324r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 512))
private noncomputable def lp3202b11324r15:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 63))
private noncomputable def lp3202b11324r16:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp3202b11324r17:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp3202b11324r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp3202b11324r19:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp3202b11324r20:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp3202b11324r21:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp3202b11324r22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp3202b11324r23:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp3202b11324r24:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp3202b11324r25:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp3202b11324r26:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp3202b11324r27:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp3202b11324r28:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp3202b11324r29:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3202b11324r30:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp3202b11324r31:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp3202b11324r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp3202b11324r33:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp3202b11324r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp3202b11324r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp3202b11324r36:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3202b11324r37:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp3202b11324r38:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp3202b11324r39:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp3202b11324r40:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp3202b11324r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp3202b11324r42:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp3202b11324r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp3202b11324r44:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp3202b11324r45:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp3202b11324r46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp3202b11324r47:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp3202b11324r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp3202b11324r49:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp3202b11324r50:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp3202b11324r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp3202b11324r52:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp3202b11324r53:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp3202b11324r54:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp3202b11324r55:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp3202b11324r56:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp3202b11324r57:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27843561767) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6312647538) (.v 3))) (.mul (17390205442) (.sub (.v 4) (.v 5)))) (.mul (-23702836980) (.v 6))) (.mul (782101259) (.sub (.v 7) (.v 5)))) (.mul (3558134681) (.v 8))) (.mul (908615435) (.v 9))) (.mul (1352544232) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (1241315727) (.v 12))) (.mul (1691468797) (.v 13))) (.mul (352309526) (.v 14))) (.k 0)
private noncomputable def lp3202b11324r58:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp3202b11324r59:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp3202b11324r60:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp3202b11324r61:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp3202b11324r62:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp3202b11324r63:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp3202b11324r64:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3202b11324r65:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp3202b11324r66:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp3202b11324r67:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp3202b11324r68:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp3202b11324r69:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp3202b11324r70:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp3202b11324r71:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp3202b11324r72:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lp3202b11324r73:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp3202b11324r74:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp3202b11324r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp3202b11324r76:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp3202b11324r77:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def lp3202b11324r78:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp3202b11324r79:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3202b11324r80:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp3202b11324r81:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp3202b11324r82:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp3202b11324r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp3202b11324r84:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp3202b11324r85:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp3202b11324r86:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp3202b11324r87:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp3202b11324r88:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp3202b11324r89:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp3202b11324r90:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp3202b11324r91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp3202b11324r92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp3202b11324r93:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp3202b11324r94:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp3202b11324r95:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp3202b11324r96:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp3202b11324r97:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp3202b11324r98:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp3202b11324r99:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3202b11324r100:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp3202b11324r101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp3202b11324r102:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp3202b11324r103:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp3202b11324r104:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp3202b11324r105:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp3202b11324r106:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp3202b11324r107:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp3202b11324r108:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3202b11324r109:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 258))
private noncomputable def lp3202b11324r110:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp3202b11324r111:FQ.R:=.le (.mul (4) (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3202b11324r112:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp3202b11324r113:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp3202b11324r114:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp3202b11324r115:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp3202b11324r116:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp3202b11324r117:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp3202b11324r118:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r119:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp3202b11324r120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3202b11324r121:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp3202b11324r122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3202b11324r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3202b11324r124:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3202b11324r125:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3202b11324r126:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp3202b11324r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp3202b11324r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp3202b11324r130:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp3202b11324r131:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp3202b11324r132:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp3202b11324r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r136:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp3202b11324r137:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3202b11324r138:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp3202b11324r139:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp3202b11324r140:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp3202b11324r141:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp3202b11324r142:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27843561767) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6312647538) (.v 3))) (.mul (17390205442) (.sub (.v 4) (.v 5)))) (.mul (-23702836980) (.v 6))) (.mul (782101259) (.sub (.v 7) (.v 5)))) (.mul (3558134681) (.v 8))) (.mul (5000) (.v 6))) (.mul (908615435) (.v 9))) (.mul (1352544232) (.v 10))) (.mul (-15324306193) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (1241315727) (.v 13))) (.mul (1691468797) (.v 14))) (.mul (352309526) (.v 15))) (.k 0)
private noncomputable def lp3202b11324r143:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp3202b11324r144:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp3202b11324r145:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp3202b11324r146:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3202b11324r147:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r148:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp3202b11324r149:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp3202b11324r150:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp3202b11324r151:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp3202b11324r152:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp3202b11324r153:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp3202b11324r154:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp3202b11324r155:FQ.R:=.le (.mul (3) (.k 512)) (.v 14)
private noncomputable def lp3202b11324r156:FQ.R:=.le (.mul (15) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r157:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp3202b11324r158:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp3202b11324r159:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp3202b11324r160:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3202b11324r161:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp3202b11324r162:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r163:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3202b11324r164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp3202b11324r165:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r166:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp3202b11324r167:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp3202b11324r168:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp3202b11324r169:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp3202b11324r170:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp3202b11324r171:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp3202b11324r172:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp3202b11324r173:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp3202b11324r174:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp3202b11324r175:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp3202b11324r176:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp3202b11324r177:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp3202b11324r178:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3202b11324r179:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def lp3202b11324r180:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp3202b11324r181:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp3202b11324r182:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp3202b11324r183:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp3202b11324r184:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp3202b11324r185:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def lp3202b11324r186:FQ.R:=.le (.mul (7) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r187:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp3202b11324r188:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp3202b11324r189:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp3202b11324r190:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp3202b11324r191:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp3202b11324r192:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp3202b11324r193:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp3202b11324r194:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp3202b11324r195:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp3202b11324r196:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp3202b11324r197:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp3202b11324r198:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp3202b11324r199:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp3202b11324r200:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp3202b11324r201:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp3202b11324r202:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def lp3202b11324r203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp3202b11324r204:FQ.R:=.le (.mul (3) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r205:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp3202b11324r206:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp3202b11324r207:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp3202b11324r208:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp3202b11324r209:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp3202b11324r210:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp3202b11324r211:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp3202b11324r212:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r213:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp3202b11324r214:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp3202b11324r215:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp3202b11324r216:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp3202b11324r217:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp3202b11324r218:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp3202b11324r219:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp3202b11324r220:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp3202b11324r221:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp3202b11324r222:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp3202b11324r223:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3202b11324r224:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp3202b11324r225:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp3202b11324r226:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def lp3202b11324r227:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp3202b11324r228:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def lp3202b11324r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp3202b11324r230:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def lp3202b11324r231:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def lp3202b11324r232:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def lp3202b11324r233:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 512))) (.v 14)
private noncomputable def lp3202b11324r234:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp3202b11324c0:List FQ.C:=[⟨[lp3202b11324r0,lp3202b11324r1],[1,1]⟩,⟨[lp3202b11324r1,lp3202b11324r0],[1,1]⟩,⟨[lp3202b11324r2,lp3202b11324r3],[1,1]⟩]
private theorem lp3202b11324k0:FQ.allOk 1 lp3202b11324c0=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c1:List FQ.C:=[⟨[lp3202b11324r4,lp3202b11324r5,lp3202b11324r6],[2,1,1]⟩,⟨[lp3202b11324r4,lp3202b11324r7,lp3202b11324r8],[1,1,1]⟩]
private theorem lp3202b11324k1:FQ.allOk 2 lp3202b11324c1=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c2:List FQ.C:=[⟨[lp3202b11324r9,lp3202b11324r10],[1,1]⟩]
private theorem lp3202b11324k2:FQ.allOk 3 lp3202b11324c2=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c3:List FQ.C:=[⟨[lp3202b11324r11,lp3202b11324r12,lp3202b11324r13,lp3202b11324r14,lp3202b11324r15],[4,4,4,1,4]⟩,⟨[lp3202b11324r4,lp3202b11324r16,lp3202b11324r17,lp3202b11324r18,lp3202b11324r19,lp3202b11324r20,lp3202b11324r21],[10,12,-6,1,10,-6,2]⟩,⟨[lp3202b11324r4,lp3202b11324r22,lp3202b11324r23,lp3202b11324r24,lp3202b11324r25,lp3202b11324r26],[2,1,1,1,-3,1]⟩]
private theorem lp3202b11324k3:FQ.allOk 6 lp3202b11324c3=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c4:List FQ.C:=[⟨[lp3202b11324r11,lp3202b11324r22,lp3202b11324r27,lp3202b11324r28,lp3202b11324r29,lp3202b11324r30,lp3202b11324r31,lp3202b11324r32,lp3202b11324r33],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp3202b11324r11,lp3202b11324r34,lp3202b11324r35,lp3202b11324r28,lp3202b11324r36,lp3202b11324r37,lp3202b11324r38,lp3202b11324r39,lp3202b11324r40],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp3202b11324r11,lp3202b11324r34,lp3202b11324r35,lp3202b11324r28,lp3202b11324r36,lp3202b11324r37,lp3202b11324r38,lp3202b11324r39,lp3202b11324r41],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp3202b11324k4:FQ.allOk 8 lp3202b11324c4=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c5:List FQ.C:=[⟨[lp3202b11324r4,lp3202b11324r22,lp3202b11324r27,lp3202b11324r28,lp3202b11324r42,lp3202b11324r43,lp3202b11324r44,lp3202b11324r45,lp3202b11324r46,lp3202b11324r47],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp3202b11324r11,lp3202b11324r22,lp3202b11324r35,lp3202b11324r48,lp3202b11324r37,lp3202b11324r49,lp3202b11324r50,lp3202b11324r51,lp3202b11324r52,lp3202b11324r53],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp3202b11324r4,lp3202b11324r22,lp3202b11324r27,lp3202b11324r28,lp3202b11324r29,lp3202b11324r37,lp3202b11324r54,lp3202b11324r51,lp3202b11324r55,lp3202b11324r56],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem lp3202b11324k5:FQ.allOk 9 lp3202b11324c5=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c6:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r11,lp3202b11324r59,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r62,lp3202b11324r63,lp3202b11324r64,lp3202b11324r65,lp3202b11324r66,lp3202b11324r67,lp3202b11324r68,lp3202b11324r69,lp3202b11324r70],[1,3558134681,13610177008,16000,2156441233,30000000100,908615435,12174556685,1352544232,8702838480,9469468221,5530530279,-6312631538,1241315727,1691468797,352309526]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r11,lp3202b11324r59,lp3202b11324r22,lp3202b11324r61,lp3202b11324r62,lp3202b11324r63,lp3202b11324r64,lp3202b11324r65,lp3202b11324r66,lp3202b11324r67,lp3202b11324r68,lp3202b11324r69,lp3202b11324r71,lp3202b11324r72],[1,3558134681,13610177008,16000,2156441233,908615435,12174556685,1352544232,8702838480,9469468221,5530530279,-6312631538,1241315727,1691468797,30000000100,352309526]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r74,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r63,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r79,lp3202b11324r80,lp3202b11324r81],[2,7116269362,2482631454,32000,55687123534,4312882466,60000000200,1817230870,18172306701,-3156323769,3382937594,704619052,15467218237,47405705960,59999994000,11061092558]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r61,lp3202b11324r63,lp3202b11324r84,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r85],[2,7116269362,2482631454,31984238554,50232853326,28015735446,23702852980,60000000200,1817230870,18172306701,15421435406,8695102721,3382937594,704619052,15467218237,60047466382]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r86,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r87,lp3202b11324r88,lp3202b11324r89,lp3202b11324r90,lp3202b11324r91],[2,7116269362,2482631454,55687123534,4312882466,60000000200,1817230870,2705088464,8695102721,3382937594,704619052,60047466382,59999994000,23702852980,36344613402,47405673960]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r63,lp3202b11324r92,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r79,lp3202b11324r93,lp3202b11324r80],[2,7116269362,2482631454,55687091534,4312882466,60000000200,1817230870,18172306701,32000,-3156315769,3382937594,704619052,15467218237,47405673960,11061092558,59999994000]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r86,lp3202b11324r94,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r95,lp3202b11324r88,lp3202b11324r90,lp3202b11324r91],[2,7116269362,2482631454,44626030976,4312882466,60000000200,1817230870,2705088464,11061092558,8695102721,3382937594,704619052,36344613402,1533195482,36344613402,47405673960]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r61,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r96,lp3202b11324r80,lp3202b11324r90,lp3202b11324r79],[3,10674404043,3723947181,11061044558,66939046464,11999869978,5530546279,90000000300,2725846305,-1969212514,5074406391,1056928578,4057632696,67877805884,54516920103,60047466382]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r97,lp3202b11324r98,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r80,lp3202b11324r79,lp3202b11324r99],[4,14232538724,4965262908,22122121116,89252061952,8625764932,120000000400,3634461740,39746687832,22122185116,-782101259,6765875188,1409238104,119999988000,72689226804,5410176928]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r98,lp3202b11324r84,lp3202b11324r92,lp3202b11324r75,lp3202b11324r71,lp3202b11324r72],[2,7116269362,2482631454,3382937594,7279023876,48408067658,4312882466,1817230870,2705088464,19873343916,11061092558,40126650084,36344613402,8695102721,60000000200,704619052]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r98,lp3202b11324r84,lp3202b11324r92,lp3202b11324r102,lp3202b11324r103],[2,7116269362,2482631454,3382937594,7279023876,48408067658,4312882466,60000000200,1817230870,2705088464,19873343916,11061092558,40126650084,36344613402,8695102721,704619052]⟩]
private theorem lp3202b11324k6:FQ.allOk 15 lp3202b11324c6=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c7:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r104,lp3202b11324r22,lp3202b11324r60,lp3202b11324r105,lp3202b11324r65,lp3202b11324r66,lp3202b11324r106,lp3202b11324r107,lp3202b11324r77,lp3202b11324r108,lp3202b11324r109],[124,441208700444,153923150148,209742130828,3427089352708,8250907677632,299926661137,267398712892,3720000012400,45638521072,891937737826,5093515914990,80860824275,-957267044502,43686381224,67029792868,100403686704]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r104,lp3202b11324r22,lp3202b11324r60,lp3202b11324r105,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r111],[2,7116269362,2482631454,3382937594,2746638145,70185064904,33514896434,13608471685,1817230870,4312882466,60000000200,1817230870,15467218237,32867862998,-6790785509,704619052,2705088464]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r112,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r106,lp3202b11324r107,lp3202b11324r77,lp3202b11324r113,lp3202b11324r108],[6,21348808086,7447894362,10148812782,162036018040,352062105696,12938647398,180000000600,20288151486,65034392610,13940611134,209429160666,6970311564,-41166722327,2113857156,1140958754,2028816348]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r107,lp3202b11324r77,lp3202b11324r113,lp3202b11324r78,lp3202b11324r115],[12,42697616172,14895788724,20297625564,30638014072,45933613344,25877294796,360000001200,229917333648,45933625338,233799534264,63100214868,-126391124951,4227714312,3634461740,29703094554,284434259748]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r62,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r117,lp3202b11324r118,lp3202b11324r119],[2,7116269362,2482631454,3382937594,7552890870,4312882466,60000000200,2705088464,35124373984,35734493693,7128103092,46741789572,-12242478119,704619052,5854062997,908615435,20794280344]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r105,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r120],[36,128092848516,44687366172,60892876692,1519152998328,1328004189320,77631884388,1080000003600,163550754312,3998,327101520618,374297070180,1180404263880,-220364594148,12683142936,278409928266,16355075831]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r62,lp3202b11324r84,lp3202b11324r65,lp3202b11324r107,lp3202b11324r77,lp3202b11324r121,lp3202b11324r122],[40,142325387240,49652629080,67658751880,258831518950,117555963770,86257649320,1200000004000,474057099580,54101769280,349556017660,123551594300,538224142850,-244849562380,14092381040,14616700629,3555608071]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r117,lp3202b11324r123],[2,7116269362,2482631454,3382937594,36344653398,37433397560,20794280344,4543073177,4312882466,60000000200,18172306701,38319555608,-12242478119,704619052,15467218237,13629231525,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r124],[12,42697616172,14895788724,20297625564,197455132852,115566533160,109033828212,25877294796,360000001200,36344617400,109033840206,124765682064,175400407548,-73454868714,4227714312,92803309422,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r125],[24,85395232344,29791577448,40595251128,218068136376,376511535920,249531364128,218067656424,51754589592,720000002400,36344617400,218067680412,423490049896,-146909737428,8455428624,185606618844,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r62,lp3202b11324r65,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r126,lp3202b11324r127,lp3202b11324r119],[40,142325387240,49652629080,67658751880,420251517965,108588736770,86257649320,1200000004000,54101769280,719472526020,723182397030,843235333400,-244849562380,14092381040,5854062997,12318245703,298804346940]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r120],[40,142325387240,49652629080,67658751880,1687947645985,1475559979360,86257649320,1200000004000,181723126980,363446134020,415885566900,1311560213240,-244849562380,14092381040,309344364740,1999,18172306701]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r62,lp3202b11324r84,lp3202b11324r65,lp3202b11324r107,lp3202b11324r77,lp3202b11324r121,lp3202b11324r122],[40,142325387240,49652629080,67658751880,376387482720,235111927540,86257649320,1200000004000,474057099580,54101769280,584667945200,123551594300,655780106620,-244849562380,14092381040,14616700629,3555608071]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r62,lp3202b11324r84,lp3202b11324r65,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r126,lp3202b11324r123],[4,14232538724,4965262908,6765875188,26870620999,6225050098,8625764932,120000000400,5410176928,23894509208,23416251988,48291868006,58466802516,-24484956238,1409238104,908615435,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r124],[12,42697616172,14895788724,20297625564,139671866272,25877294796,360000001200,36344617400,16230518790,11994,124765682064,109033828212,8583312756,166817094792,-73454868714,4227714312,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r125],[24,85395232344,29791577448,40595251128,279343732544,51754589592,720000002400,36344617400,32461037580,23988,249531364128,218067656424,17166625512,406323424384,-146909737428,8455428624,908615435]⟩]
private theorem lp3202b11324k7:FQ.allOk 16 lp3202b11324c7=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c8:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r128,lp3202b11324r119],[40,142325387240,49652629080,67658751880,50704146875,828641613140,86257649320,1200000004000,113951699300,249494434720,350505505280,-244849562380,14092381040,59849930020,5854062997,12318245703,298804346940]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r122],[2,7116269362,2482631454,3382937594,29880470692,19261088860,18172304702,4312882466,60000000200,9086154350,18172306701,20794280344,29233401258,-12242478119,704619052,15467218237,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r123],[4,14232538724,4965262908,6765875188,37045555509,20349869020,54516918104,8625764932,120000000400,36344613402,23416251988,58466802516,-24484956238,1409238104,30934436474,908615435,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r125],[24,85395232344,29791577448,40595251128,467599500504,376511535920,218067656424,51754589592,720000002400,36344617400,218067680412,249531364128,423490049896,-146909737428,8455428624,185606618844,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r129],[4,14232538724,4965262908,6765875188,37045555509,20349869020,54516918104,8625764932,120000000400,36344613402,23416251988,58466802516,-24484956238,1409238104,30934436474,908615435,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r130,lp3202b11324r119],[260,925115017060,322742089020,439781887220,421963797460,5016623114320,560674720580,7800000026000,494321131390,1868078739740,2031920870260,-1591522155470,91600476760,142659631070,44210532332,12318245703,1819045798080]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r126,lp3202b11324r131,lp3202b11324r119],[560,1992555421360,695136807120,947222526320,586675599220,11108252755840,1207607090480,16800000056000,1595323790200,3492922086080,4907077073920,-3427893873320,197293334560,837899020280,106593373364,12318245703,3690531029040]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r131,lp3202b11324r120],[240,853952323440,297915774480,405952511280,5701006077760,517545895920,7200000024000,1090338362080,2180676804120,2495313641280,3442681101480,4426680337880,-1469097374280,84554286240,1856066188440,1999,109033828212]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r117,lp3202b11324r132],[2,7116269362,2482631454,3382937594,16251239167,37433397560,4543073177,4312882466,60000000200,18172306701,20794280344,38319555608,-12242478119,704619052,15467218237,13629231525,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r127,lp3202b11324r119],[80,284650774480,99305258160,135317503760,1578204263415,831455525300,1663542267600,172515298640,2400000008000,726892268040,1920633186680,-489699124760,28184762080,618688729480,5854062997,30490554403,773230583790]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r120],[20,71162693620,24826314540,33829375940,636030834645,737779689830,207942783450,43128824660,600000002000,90861683430,181723067010,655779946700,-122424781190,7046190520,154672182370,1999,9086152351]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r123],[22,78278962982,27308945994,37212313534,451348261337,329991984010,199895351722,47441707126,660000002200,199895373711,201478620734,394256648638,-134667259309,7750809572,170139400607,2725846305,7268923480]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r62,lp3202b11324r65,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r134,lp3202b11324r128,lp3202b11324r119],[40,142325387240,49652629080,67658751880,197055721800,478136107860,86257649320,1200000004000,54101769280,473107611960,599999940000,350505505280,-244849562380,14092381040,5854062997,12318245703,298804346940]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r134,lp3202b11324r120],[40,142325387240,49652629080,67658751880,1687947695960,1475559979360,86257649320,1200000004000,181723126980,363446134020,415885566900,1311560213240,-244849562380,14092381040,309344364740,1999,18172306701]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r62,lp3202b11324r65,lp3202b11324r107,lp3202b11324r77,lp3202b11324r121,lp3202b11324r122],[40,142325387240,49652629080,67658751880,135279924650,123551594300,117555963770,86257649320,1200000004000,474057099580,54101769280,349556017660,538224142850,-244849562380,14092381040,14616700629,3555608071]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r133,lp3202b11324r123],[22,78278962982,27308945994,37212313534,84873648598,201478620734,47441707126,660000002200,29755951115,21989,199895351722,29365304911,364891343727,-134667259309,7750809572,2725846305,7268923480]⟩]
private theorem lp3202b11324k8:FQ.allOk 16 lp3202b11324c8=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c9:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r124],[12,42697616172,14895788724,20297625564,14906184208,124765682064,25877294796,360000001200,36344617400,16230518790,11994,109033828212,8583312756,166817094792,-73454868714,4227714312,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r125],[24,85395232344,29791577448,40595251128,29812368416,249531364128,51754589592,720000002400,36344617400,32461037580,23988,218067656424,17166625512,406323424384,-146909737428,8455428624,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r133,lp3202b11324r129],[22,78278962982,27308945994,37212313534,449764992325,729782687454,201478620734,47441707126,660000002200,29755951115,21989,199895351722,394256648638,-134667259309,7750809572,2725846305,7268923480]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r130,lp3202b11324r119],[500,1779067340500,620657863500,845734398500,1967744302260,10327514178800,1078220616500,15000000050000,814585153190,3728491522060,3771507727940,-3060619529750,176154763000,138313037190,44210532332,30490554403,4756464762680]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r130,lp3202b11324r120],[120,426976161720,148957887240,202976255640,5063843127860,4426680177960,258772947960,3600000012000,545169221020,1090338402060,1247656820640,3934680639720,-734548687140,42277143120,928033094220,1999,54516914106]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r133,lp3202b11324r123],[22,78278962982,27308945994,37212313534,449764992325,729782687454,201478620734,47441707126,660000002200,29755951115,21989,199895351722,394256648638,-134667259309,7750809572,2725846305,7268923480]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r124],[12,42697616172,14895788724,20297625564,72689450788,115566533160,124765682064,109033828212,25877294796,360000001200,36344617400,109033840206,175400407548,-73454868714,4227714312,92803309422,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r131,lp3202b11324r119],[1040,3700460068240,1290968356080,1759127548880,3678236608820,22456927232800,2242698882320,31200000104000,2962744181800,6486855302720,9113143137280,-6366088621880,366401907040,1556098180520,106593373364,30490554403,9747092045240]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r131,lp3202b11324r120],[240,853952323440,297915774480,405952511280,10127686415640,8853360675760,517545895920,7200000024000,1090338362080,2180676804120,2495313641280,7869361439360,-1469097374280,84554286240,1856066188440,1999,109033828212]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r133,lp3202b11324r123],[22,78278962982,27308945994,37212313534,249869640603,329991984010,201478620734,199895351722,47441707126,660000002200,199895373711,394256648638,-134667259309,7750809572,170139400607,2725846305,7268923480]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r127,lp3202b11324r119],[60,213488080860,74478943620,101488127820,1059254358875,535780699020,1364737960640,129386473980,1800000006000,545169201030,1381934260040,-367274343570,21138571560,464016547110,5854062997,21404400053,623828410320]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r120],[20,71162693620,24826314540,33829375940,843973678065,737779789780,43128824660,600000002000,90861663440,181723067010,207942803440,655779986680,-122424781190,7046190520,154672182370,1999,9086152351]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r123],[4,14232538724,4965262908,6765875188,89745250739,74866795120,36344609404,8625764932,120000000400,36344613402,41588560688,76639111216,-24484956238,1409238104,30934436474,545169261,1272061609]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r62,lp3202b11324r65,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r135,lp3202b11324r128,lp3202b11324r119],[60,213488080860,74478943620,101488127820,149232007775,892826051700,129386473980,1800000006000,81152653920,709661417940,899999910000,525758257920,-367274343570,21138571560,5854062997,21404400053,623828410320]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r110,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r116,lp3202b11324r107,lp3202b11324r77,lp3202b11324r135,lp3202b11324r123],[4,14232538724,4965262908,6765875188,10723292491,41588560688,8625764932,120000000400,5410172930,3998,36344609404,2861104252,73778006964,-24484956238,1409238104,545169261,1272061609]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r129],[4,14232538724,4965262908,6765875188,89745250739,74866795120,36344609404,8625764932,120000000400,36344613402,41588560688,76639111216,-24484956238,1409238104,30934436474,545169261,1272061609]⟩]
private theorem lp3202b11324k9:FQ.allOk 16 lp3202b11324c9=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c10:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r130,lp3202b11324r119],[380,1352091178780,471699976260,642758142860,1194854049860,8556279293200,819447668540,11400000038000,654453142290,2798285130900,2901714299100,-2326070842610,133877619880,140486334130,44210532332,21404400053,3950913265360]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r86,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r135,lp3202b11324r123],[4,14232538724,4965262908,6765875188,126089860143,147556013928,8625764932,120000000400,5410172930,3998,41588560688,36344609404,76639111216,-24484956238,1409238104,545169261,1272061609]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r124],[12,42697616172,14895788724,20297625564,306488961064,333634189584,25877294796,360000001200,36344617400,16230518790,11994,124765682064,109033828212,175400407548,-73454868714,4227714312,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r86,lp3202b11324r63,lp3202b11324r84,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r125],[24,85395232344,29791577448,40595251128,685667156928,812646848768,51754589592,720000002400,36344617400,32461037580,23988,249531364128,218067656424,423490049896,-146909737428,8455428624,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r63,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r135,lp3202b11324r131,lp3202b11324r119],[800,2846507744800,993052581600,1353175037600,2132456104020,18914457461600,1725152986400,24000000080000,2279033986000,4989888694400,7010110105600,-4896991247600,281847620800,1196998600400,106593373364,21404400053,8317712137600]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r22,lp3202b11324r60,lp3202b11324r114,lp3202b11324r63,lp3202b11324r66,lp3202b11324r107,lp3202b11324r77,lp3202b11324r78,lp3202b11324r122],[2,7116269362,2482631454,3382937594,9086190348,19261088860,20794280344,18172304702,4312882466,60000000200,9086154350,18172306701,29233401258,-12242478119,704619052,15467218237,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r104,lp3202b11324r22,lp3202b11324r105,lp3202b11324r136,lp3202b11324r65,lp3202b11324r66,lp3202b11324r107,lp3202b11324r71,lp3202b11324r72],[6,21348808086,7447894362,10148812782,25484853393,276153589964,129624390290,14450802531,4437284436,12938647398,4437284436,338136058,56545736451,106718854386,-21724900759,180000000600,2113857156]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r100,lp3202b11324r74,lp3202b11324r35,lp3202b11324r110,lp3202b11324r42,lp3202b11324r104,lp3202b11324r22,lp3202b11324r60,lp3202b11324r105,lp3202b11324r136,lp3202b11324r65,lp3202b11324r66,lp3202b11324r137,lp3202b11324r72],[6,21348808086,7447894362,10148812782,25484853393,276153589964,129624390290,14450802531,4437284436,12938647398,180000000600,4437284436,338136058,56545736451,106718854386,21724900759,2113857156]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r105,lp3202b11324r63,lp3202b11324r84,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r138,lp3202b11324r117],[12,42697616172,14895788724,83344665156,78591086408,87978559052,62101264256,360000001200,10903385220,109033840206,190185993384,116761159883,20297625564,4227714312,92803309422,505820963236,258362174228]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r80,lp3202b11324r138,lp3202b11324r117,lp3202b11324r126],[12,42697616172,14895788724,241443750846,66171788612,40294493816,360000001200,109033840206,15731829864,116761159883,20297625564,4227714312,92803309422,183090158872,680275126756,258362174228,5451692610]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r80,lp3202b11324r138,lp3202b11324r117,lp3202b11324r133],[2,7116269362,2482631454,31154470791,14057349552,9744467086,60000000200,18172306701,11708125994,24760450018,3382937594,704619052,15467218237,9313999662,128522778376,27916771788,908615435]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r63,lp3202b11324r84,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r138,lp3202b11324r117,lp3202b11324r135],[12,42697616172,14895788724,132409898646,71322162928,102516406012,76639111216,360000001200,109033840206,124765682064,153105777283,20297625564,4227714312,92803309422,752964361556,185672939428,5451692610]⟩,⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r60,lp3202b11324r61,lp3202b11324r98,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r80,lp3202b11324r108,lp3202b11324r139,lp3202b11324r140,lp3202b11324r141],[20,71162693620,24826314540,383195206095,228192629348,43128824660,600000002000,1999,1200949327640,86951027210,33829375940,7046190520,599999940000,18172306701,1019226260630,90861533505,45638342164]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r144,lp3202b11324r71,lp3202b11324r145,lp3202b11324r146,lp3202b11324r147,lp3202b11324r148],[3,3723947181,5074406391,92584647113,28367731255,11999869978,5530546279,90000000300,2725846305,4057632696,46401654711,10674404043,84796418228,21476151173,1969212514,1056928578,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r144,lp3202b11324r145,lp3202b11324r149,lp3202b11324r150,lp3202b11324r151,lp3202b11324r69,lp3202b11324r147],[3,5074406391,67835695267,88415197637,11999869978,5530546279,90000000300,2725846305,4057632696,46401654711,10674404043,21476151173,35298514536,24748951846,-1969212514,3723947181,1056928578]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r98,lp3202b11324r64,lp3202b11324r152,lp3202b11324r153,lp3202b11324r154,lp3202b11324r155,lp3202b11324r156,lp3202b11324r80,lp3202b11324r81],[1,3558134681,4140708787,2156441233,30000000100,908615435,1352544232,5530546279,21000,23702831980,-6312626538,15324306193,1241315727,1691468797,352309526,29999997000,5530525279]⟩]
private theorem lp3202b11324k10:FQ.allOk 16 lp3202b11324c10=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c11:List FQ.C:=[⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r157,lp3202b11324r158,lp3202b11324r153,lp3202b11324r154,lp3202b11324r155,lp3202b11324r156,lp3202b11324r85,lp3202b11324r90],[3,10674404043,55687060534,21374256068,15938295006,9468971307,90000000300,2725846305,4057632696,15421435406,18374590460,45972918579,3723947181,5074406391,1056928578,66939046464,54516920103]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r98,lp3202b11324r159,lp3202b11324r153,lp3202b11324r154,lp3202b11324r155,lp3202b11324r156,lp3202b11324r80,lp3202b11324r85,lp3202b11324r139,lp3202b11324r96],[1,3558134681,23702831980,4140708787,2156441233,30000000100,908615435,6312647538,17390205442,15324306193,1241315727,1691468797,352309526,29999997000,782101259,22920751721,1352544232]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r152,lp3202b11324r153,lp3202b11324r154,lp3202b11324r155,lp3202b11324r156,lp3202b11324r88,lp3202b11324r90,lp3202b11324r160],[3,10674404043,11061029558,66939046464,11999869978,5530546279,90000000300,2725846305,4057632696,-7876850056,45972918579,3723947181,5074406391,1056928578,67877805884,54516920103,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r145,lp3202b11324r153,lp3202b11324r161,lp3202b11324r162,lp3202b11324r163],[3,10674404043,3723947181,5074406391,32537180731,88415197637,11999869978,5530546279,90000000300,2725846305,4057632696,46401654711,21476151173,45972918579,-1969212514,1056928578,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r153,lp3202b11324r164,lp3202b11324r70,lp3202b11324r165,lp3202b11324r80,lp3202b11324r166,lp3202b11324r90],[3,10674404043,3723947181,71108495940,66939046464,11999869978,5530546279,90000000300,2725846305,4057632696,45972918579,-1969212514,5074406391,1056928578,67877805884,60047466382,54516920103]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r145,lp3202b11324r153,lp3202b11324r164,lp3202b11324r70,lp3202b11324r165,lp3202b11324r167],[3,10674404043,3723947181,32537180731,88415197637,11999869978,5530546279,90000000300,2725846305,4057632696,46401654711,21476151173,45972918579,-1969212514,5074406391,1056928578,60047466382]⟩]
private theorem lp3202b11324k11:FQ.allOk 16 lp3202b11324c11=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c12:List FQ.C:=[⟨[lp3202b11324r57,lp3202b11324r58,lp3202b11324r73,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r60,lp3202b11324r61,lp3202b11324r63,lp3202b11324r168,lp3202b11324r75,lp3202b11324r76,lp3202b11324r77,lp3202b11324r78,lp3202b11324r79,lp3202b11324r80,lp3202b11324r115,lp3202b11324r169],[10,35581346810,12413157270,245252243996,32625536888,11061124558,300000001000,9086154350,90861533505,22122089116,-15781578845,16914687970,3523095260,77336091185,237028369800,255755471768,22122089116,22122089116]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r170,lp3202b11324r63,lp3202b11324r101,lp3202b11324r171,lp3202b11324r98,lp3202b11324r144,lp3202b11324r71,lp3202b11324r145,lp3202b11324r172,lp3202b11324r148],[4,4965262908,6765875188,185231944455,77263603841,8625764932,120000000400,2852360481,782101259,5410176928,28015168947,782101259,31507400224,14232538724,92056957488,91202717794,1409238104,69560821768]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r144,lp3202b11324r71,lp3202b11324r174,lp3202b11324r172,lp3202b11324r175],[5,6206578635,8457343985,118514159900,51517611058,26981078418,40015605424,29233399259,150000000500,4543077175,6762721160,8337630387,33066387964,17790673405,61264075204,6725890207,1761547630,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r144,lp3202b11324r71,lp3202b11324r176,lp3202b11324r147,lp3202b11324r175],[5,6206578635,8457343985,118514159900,51517611058,26981078418,40015605424,29233399259,150000000500,4543077175,6762721160,8337630387,33066387964,17790673405,61264075204,6725890207,1761547630,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r170,lp3202b11324r63,lp3202b11324r101,lp3202b11324r171,lp3202b11324r144,lp3202b11324r145,lp3202b11324r149,lp3202b11324r150,lp3202b11324r177,lp3202b11324r178,lp3202b11324r147],[2,2482631454,3382937594,72745105458,32052985830,4312882466,60000000200,1817230870,2705088464,25482743864,1817230870,7116269362,32700019266,23532343024,5543346898,32867862998,6790785509,704619052]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r101,lp3202b11324r71,lp3202b11324r145,lp3202b11324r152,lp3202b11324r69,lp3202b11324r179,lp3202b11324r180,lp3202b11324r165,lp3202b11324r181],[3,10674404043,84469381721,20252465863,11999869978,5530546279,90000000300,2725846305,4057632696,54516920103,74122014185,13360885781,-7876850056,3723947181,5074406391,30023733191,1056928578,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r101,lp3202b11324r71,lp3202b11324r145,lp3202b11324r152,lp3202b11324r182,lp3202b11324r183,lp3202b11324r70,lp3202b11324r162,lp3202b11324r181],[3,10674404043,84469381721,20252465863,11999869978,5530546279,90000000300,2725846305,4057632696,54516920103,74122014185,13360885781,-7876850056,30023733191,3723947181,5074406391,1056928578,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r101,lp3202b11324r71,lp3202b11324r145,lp3202b11324r152,lp3202b11324r184,lp3202b11324r183,lp3202b11324r185,lp3202b11324r186,lp3202b11324r181],[3,10674404043,84469381721,20252465863,11999869978,5530546279,90000000300,2725846305,4057632696,54516920103,74122014185,13360885781,-7876850056,30023733191,3723947181,5074406391,1056928578,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r101,lp3202b11324r144,lp3202b11324r145,lp3202b11324r152,lp3202b11324r187,lp3202b11324r188,lp3202b11324r189,lp3202b11324r190,lp3202b11324r181,lp3202b11324r191],[3,84469381721,20252465863,11999869978,5530546279,90000000300,2725846305,4057632696,54516920103,10674404043,13360885781,-7876850056,3723947181,5074406391,8350328376,1056928578,30023733191,19111522463]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r64,lp3202b11324r152,lp3202b11324r192,lp3202b11324r188,lp3202b11324r189,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r195],[3,38235568743,34066119267,11999869978,5530546279,90000000300,2725846305,4057632696,13528727514,32872927197,-7876850056,27174539185,5074406391,8350328376,1056928578,3723947181,7188263547,-10674404043]⟩,⟨[lp3202b11324r142,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r98,lp3202b11324r64,lp3202b11324r152,lp3202b11324r188,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r196,lp3202b11324r197,lp3202b11324r80,lp3202b11324r81],[3,12422126361,6469323699,90000000300,2725846305,4057632696,16591638837,63000,71108495940,-18937879614,5074406391,1056928578,3723947181,7188263547,-4792193695,3558134681,89999991000,16591575837]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r157,lp3202b11324r158,lp3202b11324r188,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r196,lp3202b11324r197,lp3202b11324r85,lp3202b11324r90],[3,55687060534,21374256068,15938295006,9468971307,90000000300,2725846305,4057632696,15421435406,18374590460,5074406391,1056928578,3723947181,7188263547,-4792193695,3558134681,66939046464,54516920103]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r98,lp3202b11324r159,lp3202b11324r188,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r196,lp3202b11324r197,lp3202b11324r80,lp3202b11324r85,lp3202b11324r139,lp3202b11324r96],[3,71108495940,12422126361,6469323699,90000000300,2725846305,18937942614,52170616326,5074406391,1056928578,3723947181,7188263547,-4792193695,3558134681,89999991000,2346303777,68762255163,4057632696]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r152,lp3202b11324r188,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r196,lp3202b11324r197,lp3202b11324r88,lp3202b11324r90,lp3202b11324r160],[3,11061029558,66939046464,11999869978,5530546279,90000000300,2725846305,4057632696,-7876850056,5074406391,1056928578,3723947181,7188263547,-4792193695,3558134681,67877805884,54516920103,60047466382]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r63,lp3202b11324r101,lp3202b11324r64,lp3202b11324r144,lp3202b11324r152,lp3202b11324r192,lp3202b11324r188,lp3202b11324r190,lp3202b11324r193,lp3202b11324r194,lp3202b11324r198],[3,38235568743,34066119267,11999869978,5530546279,90000000300,2725846305,4057632696,13528727514,32872927197,2324075667,-7876850056,27174539185,5074406391,1056928578,3723947181,7188263547,8350328376]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r63,lp3202b11324r171,lp3202b11324r71,lp3202b11324r199,lp3202b11324r200,lp3202b11324r201,lp3202b11324r151,lp3202b11324r69,lp3202b11324r147],[16,56930154896,27063500752,267871064612,55188366346,257251553864,480000001600,14537846960,10799249215,10841458497,89691330074,156942255196,111374247068,44568423598,-201065577142,30436533382,19861051632,5636952416]⟩]
private theorem lp3202b11324k12:FQ.allOk 17 lp3202b11324c12=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c13:List FQ.C:=[⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r71,lp3202b11324r199,lp3202b11324r201,lp3202b11324r161,lp3202b11324r162,lp3202b11324r202],[12,42697616172,14895788724,20297625564,217877538884,49878394972,167999467912,360000001200,10903385220,16230530784,9199172892,75755617768,109741734336,71061086558,-146816704326,16592600665,4227714312,4504641682]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r71,lp3202b11324r145,lp3202b11324r199,lp3202b11324r201,lp3202b11324r203,lp3202b11324r69,lp3202b11324r179,lp3202b11324r204],[5,17790673405,91533081482,24536532640,69249004683,150000000500,4543077175,6762721160,1580667864,30814067123,43473401799,2252320841,29233399259,-60047466382,6725890207,6206578635,8457343985,1761547630]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r173,lp3202b11324r22,lp3202b11324r68,lp3202b11324r170,lp3202b11324r171,lp3202b11324r205,lp3202b11324r201,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r207,lp3202b11324r80,lp3202b11324r208],[78,277534505118,131934566166,328760502863,75524478597,168202416174,2340000007800,22819262535,370112513232,1256977422067,3588378243882,3344142682550,-649262566011,96822626706,27480143028,48052741395,1969887252768,86712515484]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r110,lp3202b11324r22,lp3202b11324r68,lp3202b11324r170,lp3202b11324r171,lp3202b11324r205,lp3202b11324r201,lp3202b11324r209,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r210],[6,21348808086,10148812782,107490382330,122008215792,126027433166,12938647398,180000000600,5451692610,30934436474,29274916940,62342006956,36261582038,99530183310,-20372356527,7447894362,2113857156,8115265392]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r145,lp3202b11324r201,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r211,lp3202b11324r212,lp3202b11324r213],[10,35581346810,16914687970,1717349408732,3147661498762,21564412330,300000001000,90861533505,2791881342152,1074531723420,2302306508770,-434533215655,12413157270,3523095260,77336091185,655780126610,41875159681,74664165012]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r173,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r205,lp3202b11324r209,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r211,lp3202b11324r214,lp3202b11324r80,lp3202b11324r215],[14,49813885534,23680563158,187721433100,30190177262,420000001400,127206146907,8720643696,40528929626,179657711918,-53259462316,17378420178,4932333364,108270527659,161559502012,12720616090,96324737484,124660783732]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r173,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r201,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r211,lp3202b11324r212,lp3202b11324r80,lp3202b11324r216],[8,28465077448,13531750376,119521554784,53869884668,17251529864,240000000800,72689226804,17525283260,157645016064,-14708160965,9930525816,2818476208,61868872948,35050550528,3634461740,204949425472,137047006044]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r110,lp3202b11324r22,lp3202b11324r68,lp3202b11324r86,lp3202b11324r201,lp3202b11324r209,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r212,lp3202b11324r88,lp3202b11324r217,lp3202b11324r90],[2,7116269362,3382937594,47405663960,14078530042,4312882466,60000000200,2705088464,15801904652,31603805306,62252421690,-12242478119,2482631454,704619052,908615435,-80493757266,6715750302,36344613402]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r205,lp3202b11324r201,lp3202b11324r218,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r219,lp3202b11324r220,lp3202b11324r80],[2,7116269362,3382937594,90053642874,4312882466,60000000200,18172306701,24888051006,65577998668,3998,62252421690,-12242478119,2482631454,704619052,15467218237,10397140172,908615435,88569442872]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r35,lp3202b11324r110,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r145,lp3202b11324r205,lp3202b11324r201,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r221,lp3202b11324r222],[6,21348808086,10148812782,209484391644,111763347206,12938647398,180000000600,54516920103,277721026438,147353399812,414801748380,332135734670,-63985897407,7447894362,2113857156,46401654711,54516914106,5451692610]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r68,lp3202b11324r63,lp3202b11324r145,lp3202b11324r205,lp3202b11324r201,lp3202b11324r153,lp3202b11324r206,lp3202b11324r69,lp3202b11324r147,lp3202b11324r78,lp3202b11324r221,lp3202b11324r222],[6,21348808086,10148812782,111763347206,209484391644,12938647398,180000000600,54516920103,389484373644,147353399812,414801748380,332135734670,-63985897407,7447894362,2113857156,46401654711,54516914106,5451692610]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r68,lp3202b11324r170,lp3202b11324r63,lp3202b11324r171,lp3202b11324r145,lp3202b11324r205,lp3202b11324r201,lp3202b11324r209,lp3202b11324r153,lp3202b11324r223,lp3202b11324r147],[6,21348808086,7447894362,10148812782,233517815496,122008215792,12938647398,180000000600,5451692610,8115265392,30934436474,126027433166,29274916940,62342006956,36261582038,99530183310,20372356527,2113857156]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r35,lp3202b11324r22,lp3202b11324r68,lp3202b11324r170,lp3202b11324r63,lp3202b11324r171,lp3202b11324r145,lp3202b11324r205,lp3202b11324r201,lp3202b11324r209,lp3202b11324r153,lp3202b11324r147,lp3202b11324r224],[6,21348808086,7447894362,10148812782,233517815496,122008215792,12938647398,180000000600,5451692610,8115265392,30934436474,126027433166,29274916940,62342006956,36261582038,99530183310,2113857156,20372356527]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r205,lp3202b11324r199,lp3202b11324r201,lp3202b11324r209,lp3202b11324r225,lp3202b11324r195,lp3202b11324r226],[21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,-106649175220,-74720828301,7398500046]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r205,lp3202b11324r199,lp3202b11324r201,lp3202b11324r209,lp3202b11324r196,lp3202b11324r197,lp3202b11324r226],[21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,-81742232453,24906942767,7398500046]⟩,⟨[lp3202b11324r142,lp3202b11324r76,lp3202b11324r143,lp3202b11324r82,lp3202b11324r11,lp3202b11324r22,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r205,lp3202b11324r199,lp3202b11324r201,lp3202b11324r209,lp3202b11324r227,lp3202b11324r198,lp3202b11324r226],[21,26067630267,35520844737,413995572356,207940037538,177850864191,630000002100,19080924135,28403428872,2584627515,128067689412,17481100075,66282799149,-141907188336,59200262748,31928346919,74720828301,7398500046]⟩]
private theorem lp3202b11324k13:FQ.allOk 17 lp3202b11324c13=true:=by decide +kernel
@[reducible] private noncomputable def lp3202b11324c14:List FQ.C:=[⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r71,lp3202b11324r158,lp3202b11324r69,lp3202b11324r179,lp3202b11324r228,lp3202b11324r165,lp3202b11324r229],[10,35581346810,237028319800,103035222116,53962156836,53127650020,31563237690,300000001000,9086154350,13525442320,16675260774,66132775928,86946803598,26903560828,12413157270,16914687970,30023733191,3523095260,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r71,lp3202b11324r158,lp3202b11324r230,lp3202b11324r183,lp3202b11324r70,lp3202b11324r162,lp3202b11324r229],[10,35581346810,237028319800,103035222116,53962156836,53127650020,31563237690,300000001000,9086154350,13525442320,16675260774,66132775928,86946803598,26903560828,30023733191,12413157270,16914687970,3523095260,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r58,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r71,lp3202b11324r158,lp3202b11324r231,lp3202b11324r183,lp3202b11324r185,lp3202b11324r186,lp3202b11324r229],[10,35581346810,237028319800,103035222116,53962156836,53127650020,31563237690,300000001000,9086154350,13525442320,16675260774,66132775928,86946803598,26903560828,30023733191,12413157270,16914687970,3523095260,30023733191]⟩,⟨[lp3202b11324r142,lp3202b11324r82,lp3202b11324r11,lp3202b11324r173,lp3202b11324r22,lp3202b11324r83,lp3202b11324r68,lp3202b11324r61,lp3202b11324r86,lp3202b11324r62,lp3202b11324r171,lp3202b11324r144,lp3202b11324r152,lp3202b11324r179,lp3202b11324r232,lp3202b11324r233,lp3202b11324r189,lp3202b11324r234,lp3202b11324r229],[10,237028319800,103035222116,53962156836,80031210848,58466798518,300000001000,9086154350,13525442320,16675260774,66132775928,35581346810,53807121656,6350302569,12413157270,10564385401,122528150408,3523095260,30023733191]⟩]
private theorem lp3202b11324k14:FQ.allOk 18 lp3202b11324c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA6463x183:Rules53 .a 512 ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 0 ζ h.q.hc h.q.hi h.q.hK h.b0 h.cz h.pay.pos un ut ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 1 ζ h.q.hc h.q.hi h.q.hK h.b0 h.pay.pos un ut ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp3202b11324k4 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3202b11324k0 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (258) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d2x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3202b11324k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz av ez ezr erz az z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.floor ut ez erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr hz.hw z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz hz.hw z0x0 z0x1 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp3202b11324k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.pay.floor rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor rb ezr erz z0x0 z0x1
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp3202b11324k3 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp3202b11324k0 1 d0x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut ay z0x0 z0x1 z0x2 d0x0 d1x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d0x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 9 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 z0x2 d0x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d0x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 10 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 z0x2 d0x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 z0x2 d0x0 d4x1 d4x2 d4x3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d2x1 d3x0 d3x5 ve
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp3202b11324k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp3202b11324k3 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d0x1 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp3202b11324k3 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x1 d1x1 d2x0 d2x2 d4x0
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp3202b11324k1 0 um d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk z0x0 z0x1 z0x2 d0x1 d3x0 d5x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uv uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp3202b11324k6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.floor ut uv av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 14 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3202b11324k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3202b11324k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3202b11324k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k10 15 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp3202b11324k1 1 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp3202b11324k14 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp3202b11324k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 10 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 12 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp3202b11324k1 1 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp3202b11324k4 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp3202b11324k4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k12 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (179) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (358) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp3202b11324k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·exact False.elim (FQ.f9 lp3202b11324k5 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d2x0 d3x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f9 lp3202b11324k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
     ·exact False.elim (FQ.f6 lp3202b11324k3 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp3202b11324k11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp3202b11324k0 0 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d3x0
      ·exact False.elim (FQ.f1 lp3202b11324k0 0 d0x0 d2x4)
    ·rcases step53 p (1653) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (426) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 5 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 8 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp3202b11324k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp3202b11324k13 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA6463x183

section ProofsLocalPay72PriceProofA6463x119gen71br14
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpb21a135e0dr0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpb21a135e0dr1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpb21a135e0dr2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpb21a135e0dr3:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpb21a135e0dr4:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpb21a135e0dr5:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpb21a135e0dr6:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lpb21a135e0dr7:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lpb21a135e0dr8:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpb21a135e0dr9:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpb21a135e0dr10:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpb21a135e0dr11:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpb21a135e0dr12:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpb21a135e0dr13:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lpb21a135e0dr14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (5) (.v 4))
private noncomputable def lpb21a135e0dr15:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr16:FQ.R:=.le (.mul (4) (.add (.k 40) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr17:FQ.R:=.le (.v 4) (.mul (16) (.k 16))
private noncomputable def lpb21a135e0dr18:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpb21a135e0dr19:FQ.R:=.eq (.v 2) (.v 5)
private noncomputable def lpb21a135e0dr20:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lpb21a135e0dr21:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr22:FQ.R:=.le (.v 5) (.mul (16) (.k 18))
private noncomputable def lpb21a135e0dr23:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpb21a135e0dr24:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lpb21a135e0dr25:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 5))) (.mul (2) (.k 1))
private noncomputable def lpb21a135e0dr26:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul (2) (.neg (.k 46)))
private noncomputable def lpb21a135e0dr27:FQ.R:=.le (.v 4) (.mul (16) (.k 17))
private noncomputable def lpb21a135e0dr28:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpb21a135e0dr29:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpb21a135e0dr30:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpb21a135e0dr31:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpb21a135e0dr32:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpb21a135e0dr33:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpb21a135e0dr34:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpb21a135e0dr35:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lpb21a135e0dr36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (5) (.v 1))
private noncomputable def lpb21a135e0dr37:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 6)) (.v 3))
private noncomputable def lpb21a135e0dr38:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 14))
private noncomputable def lpb21a135e0dr39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (5) (.v 1))
private noncomputable def lpb21a135e0dr40:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def lpb21a135e0dr41:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def lpb21a135e0dr42:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lpb21a135e0dr43:FQ.R:=.le (.mul (4) (.add (.k 40) (.k 1))) (.add (.sub (.sub (.v 5) (.v 4)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr44:FQ.R:=.le (.v 1) (.mul (16) (.k 17))
private noncomputable def lpb21a135e0dr45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.v 6))
private noncomputable def lpb21a135e0dr46:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 44)))
private noncomputable def lpb21a135e0dr47:FQ.R:=.le (.mul (4) (.add (.k 54) (.k 1))) (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr48:FQ.R:=.le (.v 6) (.mul (16) (.k 16))
private noncomputable def lpb21a135e0dr49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lpb21a135e0dr50:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 2))
private noncomputable def lpb21a135e0dr51:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lpb21a135e0dr52:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lpb21a135e0dr53:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 5) (.mul (2) (.v 2))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lpb21a135e0dr54:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpb21a135e0dr55:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpb21a135e0dr56:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpb21a135e0dr57:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpb21a135e0dr58:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lpb21a135e0dr59:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lpb21a135e0dr60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.v 6)
private noncomputable def lpb21a135e0dr61:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpb21a135e0dr62:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpb21a135e0dr63:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpb21a135e0dr64:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpb21a135e0dr65:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpb21a135e0dr66:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpb21a135e0dr67:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpb21a135e0dr68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpb21a135e0dr69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpb21a135e0dr70:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpb21a135e0dr71:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lpb21a135e0dr72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (6) (.v 6))
private noncomputable def lpb21a135e0dr73:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 8)) (.v 0)) (.v 3))
private noncomputable def lpb21a135e0dr74:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 44)))
private noncomputable def lpb21a135e0dr75:FQ.R:=.le (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 0))) (.mul (4) (.k 54))
private noncomputable def lpb21a135e0dr76:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 0) (.v 3))) (.v 4))
private noncomputable def lpb21a135e0dr77:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 1))
private noncomputable def lpb21a135e0dr78:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.mul (4) (.v 6)))
private noncomputable def lpb21a135e0dr79:FQ.R:=.eq (.v 2) (.v 7)
private noncomputable def lpb21a135e0dr80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 1)) (.v 5))) (.mul (6) (.v 7))
private noncomputable def lpb21a135e0dr81:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 3)))
private noncomputable def lpb21a135e0dr82:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul (2) (.v 1))) (.v 0)) (.mul (3) (.v 4))) (.mul (2) (.k 1))
private noncomputable def lpb21a135e0dr83:FQ.R:=.le (.sub (.sub (.v 1) (.v 2)) (.v 4)) (.mul (2) (.neg (.k 49)))
private noncomputable def lpb21a135e0dr84:FQ.R:=.le (.add (.add (.v 8) (.v 0)) (.mul (2) (.v 4))) (.mul (4) (.k 61))
private noncomputable def lpb21a135e0dr85:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpb21a135e0dr86:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def lpb21a135e0dr87:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 6)) (.v 7)) (.mul (3) (.v 8))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 8))
private noncomputable def lpb21a135e0dr88:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 9))
private noncomputable def lpb21a135e0dr89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 9)) (.v 7))) (.mul (5) (.v 4))
private noncomputable def lpb21a135e0dr90:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 5))) (.v 0)) (.mul (2) (.k 12))
private noncomputable def lpb21a135e0dr91:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpb21a135e0dr92:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 4))) (.v 3)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpb21a135e0dr93:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def lpb21a135e0dr94:FQ.R:=.le (.add (.v 4) (.v 1)) (.v 0)
private noncomputable def lpb21a135e0dr95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.mul (5) (.v 7))
private noncomputable def lpb21a135e0dr96:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 8))) (.v 0))
private noncomputable def lpb21a135e0dr97:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 43))
private noncomputable def lpb21a135e0dr98:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 7)
private noncomputable def lpb21a135e0dr99:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 4)
private noncomputable def lpb21a135e0dr100:FQ.R:=.le (.sub (.sub (.mul (3) (.v 9)) (.mul (2) (.v 5))) (.v 0)) (.mul (2) (.k 13))
private noncomputable def lpb21a135e0dr101:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2791596085) (.v 3))) (.mul (4884608083) (.sub (.v 4) (.v 5)))) (.mul (-7676203768) (.v 6))) (.mul (2374760707) (.v 7))) (.mul (139567346) (.v 8))) (.mul (10118507910) (.v 9))) (.mul (1176158931) (.v 10))) (.mul (285905269) (.v 11))) (.mul (151140755) (.v 12))) (.mul (196026487) (.v 13))) (.k 0)
private noncomputable def lpb21a135e0dr102:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpb21a135e0dr103:FQ.R:=.le (.sub (.sub (.mul (2) (.v 14)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpb21a135e0dr104:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpb21a135e0dr105:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpb21a135e0dr106:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpb21a135e0dr107:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpb21a135e0dr108:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpb21a135e0dr109:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpb21a135e0dr110:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpb21a135e0dr111:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def lpb21a135e0dr112:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def lpb21a135e0dr113:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpb21a135e0dr114:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpb21a135e0dr115:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpb21a135e0dr116:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def lpb21a135e0dr117:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lpb21a135e0dr118:FQ.R:=.le (.mul (-6) (.v 15)) (.v 13)
private noncomputable def lpb21a135e0dr119:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def lpb21a135e0dr120:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def lpb21a135e0dr121:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpb21a135e0dr122:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpb21a135e0dr123:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpb21a135e0dr124:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 8) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def lpb21a135e0dr125:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lpb21a135e0dr126:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpb21a135e0dr127:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def lpb21a135e0dr128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.v 14)
private noncomputable def lpb21a135e0dr129:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lpb21a135e0dr130:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lpb21a135e0dr131:FQ.R:=.le (.mul (2) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def lpb21a135e0dr132:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 15))
private noncomputable def lpb21a135e0dr133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.neg (.v 14))
private noncomputable def lpb21a135e0dr134:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lpb21a135e0dr135:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def lpb21a135e0dr136:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 15)) (.v 6))
private noncomputable def lpb21a135e0dr137:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpb21a135e0dr138:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpb21a135e0dr139:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpb21a135e0dr140:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpb21a135e0dr141:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpb21a135e0dr142:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpb21a135e0dr143:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpb21a135e0dr144:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 15))
private noncomputable def lpb21a135e0dr145:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpb21a135e0dr146:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpb21a135e0dr147:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 15)) (.v 0))
private noncomputable def lpb21a135e0dr148:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def lpb21a135e0dr149:FQ.R:=.le (.v 2) (.add (.v 3) (.v 15))
private noncomputable def lpb21a135e0dr150:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpb21a135e0dr151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul (-2) (.v 14))
private noncomputable def lpb21a135e0dr152:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 13)
private noncomputable def lpb21a135e0dr153:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpb21a135e0dr154:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 16)) (.v 0))
private noncomputable def lpb21a135e0dr155:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.v 14)
private noncomputable def lpb21a135e0dr156:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpb21a135e0dr157:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (18) (.v 9))) (.mul (10) (.v 5))) (.v 8)
private noncomputable def lpb21a135e0dr158:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpb21a135e0dr159:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 8) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def lpb21a135e0dr160:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 16)))
private noncomputable def lpb21a135e0dr161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr162:FQ.R:=.le (.v 16) (.add (.v 4) (.v 0))
private noncomputable def lpb21a135e0dr163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpb21a135e0dr164:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 16)))))
private noncomputable def lpb21a135e0dr165:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 16))))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr166:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpb21a135e0dr167:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 16))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpb21a135e0dr168:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 16))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpb21a135e0dr169:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 15))))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr170:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def lpb21a135e0dr171:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpb21a135e0dr172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 15)))))
private noncomputable def lpb21a135e0dr173:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 15))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpb21a135e0dr174:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 15))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpb21a135e0dr175:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpb21a135e0dr176:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 16))) (.mul (2) (.v 15))
private noncomputable def lpb21a135e0dr177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr178:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 15))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr179:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 8)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpb21a135e0dr180:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 15))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr181:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpb21a135e0dr182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.neg (.v 14))
private noncomputable def lpb21a135e0dr183:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 16)) (.v 6))
private noncomputable def lpb21a135e0dr184:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 15))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def lpb21a135e0dr185:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 15))) (.k 1)) (.v 3)
private noncomputable def lpb21a135e0dr186:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 15))) (.mul (2) (.v 16))
private noncomputable def lpb21a135e0dr187:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2791596085) (.v 3))) (.mul (4884608083) (.sub (.v 4) (.v 5)))) (.mul (-7676203768) (.v 6))) (.mul (2374760707) (.v 7))) (.mul (120) (.v 6))) (.mul (139567346) (.v 8))) (.mul (10118507910) (.v 9))) (.mul (-4537440441) (.v 10))) (.mul (1176158931) (.v 11))) (.mul (285905269) (.v 12))) (.mul (151140755) (.v 13))) (.mul (196026487) (.v 14))) (.k 0)
private noncomputable def lpb21a135e0dr188:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def lpb21a135e0dr189:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lpb21a135e0dr190:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpb21a135e0dr191:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpb21a135e0dr192:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def lpb21a135e0dr193:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lpb21a135e0dr194:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def lpb21a135e0dr195:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpb21a135e0dr196:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpb21a135e0dr197:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def lpb21a135e0dr198:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 7)
private noncomputable def lpb21a135e0dr199:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lpb21a135e0dr200:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def lpb21a135e0dr201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (2) (.v 15))
private noncomputable def lpb21a135e0dr202:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def lpb21a135e0dr203:FQ.R:=.le (.mul (3) (.v 15)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpb21a135e0dr204:FQ.R:=.eq (.v 10) (.v 16)
private noncomputable def lpb21a135e0dr205:FQ.R:=.le (.mul (4) (.v 16)) (.v 12)
private noncomputable def lpb21a135e0dr206:FQ.R:=.le (.mul (3) (.v 16)) (.v 13)
private noncomputable def lpb21a135e0dr207:FQ.R:=.le (.mul (15) (.v 16)) (.v 14)
private noncomputable def lpb21a135e0dr208:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def lpb21a135e0dr209:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb21a135e0dr210:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lpb21a135e0dr211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (5) (.v 15))
private noncomputable def lpb21a135e0dr212:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def lpb21a135e0dr213:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10))) (.v 6))
private noncomputable def lpb21a135e0dr214:FQ.R:=.le (.v 15) (.mul (16) (.k 17))
private noncomputable def lpb21a135e0dr215:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpb21a135e0dr216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.neg (.v 14))
private noncomputable def lpb21a135e0dr217:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 17)) (.v 6))
private noncomputable def lpb21a135e0dr218:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 17)))
private noncomputable def lpb21a135e0dr219:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpb21a135e0dr220:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpb21a135e0dr221:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpb21a135e0dr222:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 17))
private noncomputable def lpb21a135e0dr223:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpb21a135e0dr224:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.k 0)
private noncomputable def lpb21a135e0dr225:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))))) (.v 14)
private noncomputable def lpb21a135e0dr226:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 16)) (.add (.v 17) (.v 4))
private noncomputable def lpb21a135e0dr227:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.v 15)
private noncomputable def lpb21a135e0dr228:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 8)
private noncomputable def lpb21a135e0dr229:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lpb21a135e0dr230:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def lpb21a135e0dr231:FQ.R:=.le (.mul (3) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpb21a135e0dr232:FQ.R:=.le (.v 16) (.v 10)
private noncomputable def lpb21a135e0dr233:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 13)
private noncomputable def lpb21a135e0dr234:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lpb21a135e0dr235:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def lpb21a135e0dr236:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lpb21a135e0dr237:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lpb21a135e0dr238:FQ.R:=.le (.mul (2) (.v 16)) (.v 12)
private noncomputable def lpb21a135e0dr239:FQ.R:=.le (.mul (0) (.v 16)) (.v 14)
private noncomputable def lpb21a135e0dr240:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpb21a135e0dr241:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 12)
private noncomputable def lpb21a135e0dr242:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lpb21a135e0dr243:FQ.R:=.le (.mul (7) (.v 16)) (.v 14)
private noncomputable def lpb21a135e0dr244:FQ.R:=.le (.sub (.v 10) (.v 16)) (.v 7)
private noncomputable def lpb21a135e0dr245:FQ.R:=.le (.mul (2) (.v 16)) (.v 10)
private noncomputable def lpb21a135e0dr246:FQ.R:=.le (.add (.mul (-4) (.v 16)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lpb21a135e0dr247:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 10)) (.v 16))
private noncomputable def lpb21a135e0dr248:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpb21a135e0dr249:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def lpb21a135e0dr250:FQ.R:=.le (.mul (4) (.v 10)) (.v 17)
private noncomputable def lpb21a135e0dr251:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def lpb21a135e0dr252:FQ.R:=.eq (.v 10) (.mul (3) (.v 16))
private noncomputable def lpb21a135e0dr253:FQ.R:=.le (.mul (4) (.v 16)) (.v 7)
private noncomputable def lpb21a135e0dr254:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 17)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpb21a135e0dr255:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 17)
private noncomputable def lpb21a135e0dr256:FQ.R:=.eq (.v 17) (.sub (.add (.mul (2) (.v 10)) (.v 16)) (.v 4))
private noncomputable def lpb21a135e0dr257:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (2) (.v 15))
private noncomputable def lpb21a135e0dr258:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (3) (.v 15))
private noncomputable def lpb21a135e0dr259:FQ.R:=.le (.mul (0) (.v 15)) (.v 14)
private noncomputable def lpb21a135e0dr260:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 17)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpb21a135e0dr261:FQ.R:=.eq (.v 17) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lpb21a135e0dr262:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (4) (.v 16))
private noncomputable def lpb21a135e0dr263:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def lpb21a135e0dr264:FQ.R:=.le (.mul (3) (.v 16)) (.v 14)
private noncomputable def lpb21a135e0dr265:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (5) (.v 15))
private noncomputable def lpb21a135e0dr266:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpb21a135e0dr267:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 16)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lpb21a135e0dr268:FQ.R:=.eq (.v 16) (.sub (.add (.mul (2) (.v 10)) (.v 17)) (.v 4))
private noncomputable def lpb21a135e0dr269:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10))) (.v 6))
private noncomputable def lpb21a135e0dr270:FQ.R:=.le (.v 15) (.mul (16) (.k 16))
private noncomputable def lpb21a135e0dr271:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.add (.add (.v 3) (.v 17)) (.mul (2) (.v 6)))
private noncomputable def lpb21a135e0dr272:FQ.R:=.le (.add (.sub (.sub (.v 16) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 40))
private noncomputable def lpb21a135e0dr273:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 15)
private noncomputable def lpb21a135e0dr274:FQ.R:=.le (.add (.sub (.sub (.v 16) (.v 4)) (.v 17)) (.mul (2) (.v 6))) (.mul (4) (.k 43))
private noncomputable def lpb21a135e0dr275:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 15)
private noncomputable def lpb21a135e0dr276:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lpb21a135e0dr277:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10))) (.v 6))
private noncomputable def lpb21a135e0dr278:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 15)
private noncomputable def lpb21a135e0dr279:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpb21a135e0dr280:FQ.R:=.le (.v 17) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpb21a135e0dr281:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (6) (.v 15))
private noncomputable def lpb21a135e0dr282:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (18) (.v 9))) (.mul (10) (.v 5))) (.v 8)
private noncomputable def lpb21a135e0dr283:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (6) (.v 15))
private noncomputable def lpb21a135e0dr284:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lpb21a135e0dr285:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr286:FQ.R:=.le (.v 8) (.k 853)
private noncomputable def lpb21a135e0dr287:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpb21a135e0dr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr289:FQ.R:=.le (.add (.sub (.sub (.v 17) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lpb21a135e0dr290:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 8)
private noncomputable def lpb21a135e0dr291:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 17) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpb21a135e0dr292:FQ.R:=.le (.v 16) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpb21a135e0dr293:FQ.R:=.le (.mul (2) (.add (.neg (.k 44)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpb21a135e0dr294:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 8))
private noncomputable def lpb21a135e0dr295:FQ.R:=.le (.v 17) (.k 341)
private noncomputable def lpb21a135e0dr296:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr297:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 17)
private noncomputable def lpb21a135e0dr298:FQ.R:=.le (.mul (4) (.add (.k 61) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpb21a135e0dr299:FQ.R:=.le (.mul (2) (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpb21a135e0dr300:FQ.R:=.le (.mul (5) (.v 17)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpb21a135e0dr301:FQ.R:=.le (.mul (2) (.add (.neg (.k 46)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lpb21a135e0dr302:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpb21a135e0dr303:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 8)
private noncomputable def lpb21a135e0dr304:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def lpb21a135e0dr305:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpb21a135e0dr306:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpb21a135e0dr307:FQ.R:=.eq (.v 10) (.mul (2) (.v 15))
private noncomputable def lpb21a135e0dr308:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def lpb21a135e0dr309:FQ.R:=.eq (.v 10) (.mul (3) (.v 15))
private noncomputable def lpb21a135e0dr310:FQ.R:=.le (.mul (4) (.v 15)) (.v 10)
private noncomputable def lpb21a135e0dr311:FQ.R:=.le (.mul (4) (.v 15)) (.v 7)
private noncomputable def lpb21a135e0dr312:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 17))
private noncomputable def lpb21a135e0dr313:FQ.R:=.le (.mul (3) (.v 17)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpb21a135e0dr314:FQ.R:=.le (.sub (.v 18) (.v 16)) (.v 12)
private noncomputable def lpb21a135e0dr315:FQ.R:=.le (.v 18) (.v 16)
private noncomputable def lpb21a135e0dr316:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 17)) (.v 4))) (.v 18)
private noncomputable def lpb21a135e0dr317:FQ.R:=.le (.sub (.v 18) (.mul (2) (.v 16))) (.v 13)
private noncomputable def lpb21a135e0dr318:FQ.R:=.le (.v 18) (.mul (2) (.v 16))
private noncomputable def lpb21a135e0dr319:FQ.R:=.le (.v 18) (.mul (3) (.v 16))
private noncomputable def lpb21a135e0dr320:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def lpb21a135e0dr321:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpb21a135e0dr322:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lpb21a135e0dr323:FQ.R:=.le (.k 256) (.v 17)
private noncomputable def lpb21a135e0dr324:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 18))
private noncomputable def lpb21a135e0dr325:FQ.R:=.eq (.v 10) (.v 17)
private noncomputable def lpb21a135e0dr326:FQ.R:=.le (.mul (4) (.v 17)) (.v 12)
private noncomputable def lpb21a135e0dr327:FQ.R:=.le (.mul (3) (.v 17)) (.v 13)
private noncomputable def lpb21a135e0dr328:FQ.R:=.le (.mul (15) (.v 17)) (.v 14)
private noncomputable def lpb21a135e0dr329:FQ.R:=.le (.v 18) (.k 0)
private noncomputable def lpb21a135e0dr330:FQ.R:=.le (.add (.mul (-4) (.v 16)) (.mul (2) (.v 18))) (.v 14)
private noncomputable def lpb21a135e0dr331:FQ.R:=.le (.sub (.v 10) (.v 17)) (.v 7)
private noncomputable def lpb21a135e0dr332:FQ.R:=.le (.sub (.v 19) (.mul (2) (.v 17))) (.v 13)
private noncomputable def lpb21a135e0dr333:FQ.R:=.le (.add (.mul (-4) (.v 17)) (.mul (2) (.v 19))) (.v 14)
private noncomputable def lpb21a135e0dr334:FQ.R:=.le (.mul (4) (.v 10)) (.v 19)
private noncomputable def lpb21a135e0dr335:FQ.R:=.eq (.v 10) (.mul (3) (.v 17))
@[reducible] private noncomputable def lpb21a135e0dc0:List FQ.C:=[⟨[lpb21a135e0dr0,lpb21a135e0dr1],[1,1]⟩]
private theorem lpb21a135e0dk0:FQ.allOk 1 lpb21a135e0dc0=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc1:List FQ.C:=[⟨[lpb21a135e0dr2,lpb21a135e0dr3,lpb21a135e0dr4],[1,1,1]⟩,⟨[lpb21a135e0dr5,lpb21a135e0dr6,lpb21a135e0dr7],[1,1,1]⟩]
private theorem lpb21a135e0dk1:FQ.allOk 2 lpb21a135e0dc1=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc2:List FQ.C:=[⟨[lpb21a135e0dr8,lpb21a135e0dr9],[1,1]⟩]
private theorem lpb21a135e0dk2:FQ.allOk 3 lpb21a135e0dc2=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc3:List FQ.C:=[⟨[lpb21a135e0dr10,lpb21a135e0dr11,lpb21a135e0dr12,lpb21a135e0dr13],[1,1,1,1]⟩]
private theorem lpb21a135e0dk3:FQ.allOk 5 lpb21a135e0dc3=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc4:List FQ.C:=[⟨[lpb21a135e0dr2,lpb21a135e0dr14,lpb21a135e0dr15,lpb21a135e0dr16,lpb21a135e0dr17],[16,1,4,4,5]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr18,lpb21a135e0dr19,lpb21a135e0dr20,lpb21a135e0dr21,lpb21a135e0dr22],[4,3,2,2,3,2]⟩,⟨[lpb21a135e0dr23,lpb21a135e0dr24,lpb21a135e0dr25,lpb21a135e0dr26,lpb21a135e0dr27],[-1,1,1,3,1]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr28,lpb21a135e0dr29,lpb21a135e0dr30,lpb21a135e0dr31,lpb21a135e0dr32],[2,1,1,1,-3,1]⟩]
private theorem lpb21a135e0dk4:FQ.allOk 6 lpb21a135e0dc4=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc5:List FQ.C:=[⟨[lpb21a135e0dr2,lpb21a135e0dr33,lpb21a135e0dr34,lpb21a135e0dr35,lpb21a135e0dr36,lpb21a135e0dr31,lpb21a135e0dr37,lpb21a135e0dr38],[10,1,16,-18,3,-18,6,10]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr34,lpb21a135e0dr39,lpb21a135e0dr40,lpb21a135e0dr41,lpb21a135e0dr42,lpb21a135e0dr43,lpb21a135e0dr44],[34,4,3,-18,6,2,18,11]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr18,lpb21a135e0dr45,lpb21a135e0dr46,lpb21a135e0dr47,lpb21a135e0dr48],[16,-4,1,8,4,6]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr28,lpb21a135e0dr49,lpb21a135e0dr50,lpb21a135e0dr51,lpb21a135e0dr52,lpb21a135e0dr53],[80,24,7,14,3,12,17]⟩]
private theorem lpb21a135e0dk5:FQ.allOk 7 lpb21a135e0dc5=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc6:List FQ.C:=[⟨[lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr54,lpb21a135e0dr55,lpb21a135e0dr56,lpb21a135e0dr57,lpb21a135e0dr58,lpb21a135e0dr59,lpb21a135e0dr60,lpb21a135e0dr61],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[lpb21a135e0dr10,lpb21a135e0dr62,lpb21a135e0dr63,lpb21a135e0dr55,lpb21a135e0dr64,lpb21a135e0dr57,lpb21a135e0dr65,lpb21a135e0dr66,lpb21a135e0dr67,lpb21a135e0dr68],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpb21a135e0dr10,lpb21a135e0dr62,lpb21a135e0dr63,lpb21a135e0dr55,lpb21a135e0dr64,lpb21a135e0dr57,lpb21a135e0dr65,lpb21a135e0dr66,lpb21a135e0dr67,lpb21a135e0dr69],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr28,lpb21a135e0dr54,lpb21a135e0dr55,lpb21a135e0dr70,lpb21a135e0dr71,lpb21a135e0dr72,lpb21a135e0dr73,lpb21a135e0dr74,lpb21a135e0dr75],[5,3,3,11,1,6,-1,4,10,4]⟩,⟨[lpb21a135e0dr10,lpb21a135e0dr76,lpb21a135e0dr77,lpb21a135e0dr78,lpb21a135e0dr79,lpb21a135e0dr80,lpb21a135e0dr81,lpb21a135e0dr82,lpb21a135e0dr83,lpb21a135e0dr84],[24,7,4,3,30,-5,12,13,50,20]⟩]
private theorem lpb21a135e0dk6:FQ.allOk 9 lpb21a135e0dc6=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc7:List FQ.C:=[⟨[lpb21a135e0dr2,lpb21a135e0dr28,lpb21a135e0dr63,lpb21a135e0dr55,lpb21a135e0dr85,lpb21a135e0dr86,lpb21a135e0dr87,lpb21a135e0dr88,lpb21a135e0dr89,lpb21a135e0dr90,lpb21a135e0dr91],[4,24,12,12,1,16,6,-18,3,10,24]⟩,⟨[lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr63,lpb21a135e0dr55,lpb21a135e0dr92,lpb21a135e0dr93,lpb21a135e0dr94,lpb21a135e0dr95,lpb21a135e0dr96,lpb21a135e0dr97,lpb21a135e0dr98],[40,84,36,12,12,8,36,-3,4,36,23]⟩,⟨[lpb21a135e0dr2,lpb21a135e0dr28,lpb21a135e0dr63,lpb21a135e0dr55,lpb21a135e0dr86,lpb21a135e0dr87,lpb21a135e0dr88,lpb21a135e0dr89,lpb21a135e0dr99,lpb21a135e0dr100,lpb21a135e0dr91],[4,24,12,12,16,6,-18,3,1,10,24]⟩]
private theorem lpb21a135e0dk7:FQ.allOk 10 lpb21a135e0dc7=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc8:List FQ.C:=[⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr10,lpb21a135e0dr103,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr109,lpb21a135e0dr110,lpb21a135e0dr111,lpb21a135e0dr112,lpb21a135e0dr113,lpb21a135e0dr114,lpb21a135e0dr115],[2,4749521414,8043817111,160,418702024,2352317862,279134692,20237015820,3814921791,5954294695,3814921631,5583191210,-5583191530,571810538,302281510,392052974]⟩]
private theorem lpb21a135e0dk8:FQ.allOk 15 lpb21a135e0dc8=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc9:List FQ.C:=[⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr10,lpb21a135e0dr103,lpb21a135e0dr104,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr109,lpb21a135e0dr116,lpb21a135e0dr110,lpb21a135e0dr111,lpb21a135e0dr112,lpb21a135e0dr113,lpb21a135e0dr114,lpb21a135e0dr117,lpb21a135e0dr118],[2,4749521414,8043817111,160,418702024,279134692,20237015820,3814921791,5954294695,18,3814921631,5583191210,-5583191530,571810538,302281510,2352317862,392052974]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr124,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr129,lpb21a135e0dr130],[12,28497128484,3430863228,1813689060,10920117568,57252524752,25119133956,2512212144,75366364902,32657264802,558269384,6899240855,36039246724,66995316060,-13957482095,14113907172,2352317844]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr124,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr127,lpb21a135e0dr131,lpb21a135e0dr130],[12,28497128484,3430863228,1813689060,10920117568,57252524752,25119133956,2512212144,14113907172,75366364902,32657264802,558269384,6742815778,36039246724,66995316060,13957482095,2352317844]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr63,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr136,lpb21a135e0dr137,lpb21a135e0dr138],[12,28497128484,3430863228,47222693908,37487799856,40000012000,14113907172,1674808152,92114446422,29307648498,585,14653824249,1813689060,2352317844,12114426016,86500882980,80000019200]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr136,lpb21a135e0dr139,lpb21a135e0dr140],[4,9499042828,1143621076,1600,39162607952,837404048,4704635724,558269384,30704815474,9769216166,195,4884608083,604563020,784105948,30704816672,37592451364,11166384340]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr142],[4,9499042828,1143621076,24647602064,29874394988,14515004288,15352408336,4704635724,558269384,30704815474,9769216166,195,6057213008,4884608083,604563020,784105948,34890840668]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr137,lpb21a135e0dr143,lpb21a135e0dr144,lpb21a135e0dr145,lpb21a135e0dr146],[4,9499042828,1143621076,39162607952,837404048,4704635724,558269384,40474031640,195,4884608083,604563020,784105948,34890840668,37592451364,15352408336,19538432332,30704815072]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr108,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr147,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr136,lpb21a135e0dr148,lpb21a135e0dr139],[4,9499042828,1143621076,39162606352,837404048,4704635724,558269384,61409630948,40474031640,195,1600,4884608083,604563020,784105948,30704815072,11166384340,37592451364]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr148,lpb21a135e0dr149,lpb21a135e0dr143,lpb21a135e0dr145,lpb21a135e0dr146],[4,9499042828,1143621076,39162607952,837404048,4704635724,558269384,40474031640,195,4884608083,604563020,784105948,11166384340,30704816672,6887634692,19538432332,30704815072]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr150,lpb21a135e0dr147,lpb21a135e0dr133,lpb21a135e0dr129,lpb21a135e0dr130],[4,9499042828,1143621076,604563020,15445132388,23717473964,837404048,558269384,30704815474,9769216166,2531861003,15259682684,11166384340,19538432332,4884608083,4704635724,784105948]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr150,lpb21a135e0dr147,lpb21a135e0dr151,lpb21a135e0dr152],[4,9499042828,1143621076,604563020,15445132388,23717473964,837404048,4704635724,558269384,30704815474,9769216166,2711833362,15259682684,11166384340,19538432332,4884608083,784105948]⟩]
private theorem lpb21a135e0dk9:FQ.allOk 16 lpb21a135e0dc9=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc10:List FQ.C:=[⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr153,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr156,lpb21a135e0dr157],[4,9499042828,1143621076,604563020,25039867522,65605627476,5582195786,837404048,4704635724,2791346920,2885119017,5499939428,2790848866,44662547380,-8374289925,784105948,30425182728,558269384]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr159,lpb21a135e0dr125,lpb21a135e0dr126,lpb21a135e0dr110,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr160],[6,14248564242,1715431614,906844530,2228112540,13249919728,1256106072,7056953586,33497658030,50242749429,3769065423,279134692,7119399193,31269543090,12559566978,-15353155555,1176158922,33497658030]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr161],[4,9499042828,1143621076,604563020,7898525788,15443138020,6978368900,837404048,4704635724,2791346920,32099491226,8374540414,93772097,1394675752,27914465860,-5582943005,784105948,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr162,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr163],[4,9499042828,1143621076,604563020,4839492130,7898525788,837404048,4704635724,2791346920,39077860126,1396171514,93772097,8373044652,13214527950,14699937910,-5582943005,784105948,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr164],[4,9499042828,1143621076,604563020,8374042360,7898525788,23817181980,837404048,4704635724,2791346920,40474031640,8373044652,93772097,13955738492,16749078180,-5582943005,784105948,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr165,lpb21a135e0dr166],[140,332466498980,40026737660,21159705700,303562768955,39203836540,526583091340,251206281180,29309141680,164662250340,1074668541590,341922565810,3282023395,921159444540,-195403005175,27443708180,698085757,9071628463]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr167],[12,28497128484,3430863228,1813689060,27913474000,23695577364,71451545940,2512212144,14113907172,5582693840,121422094920,25119133956,281316291,41867215476,50247234540,-16748829015,2352317844,139567346]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr168],[12,28497128484,3430863228,1813689060,33496167840,23695577364,82616933620,2512212144,14113907172,2791346920,121422094920,25119133956,281316291,41867215476,55829928380,-16748829015,2352317844,69783673]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr169,lpb21a135e0dr170,lpb21a135e0dr171],[68,161483728076,19441558292,10277571340,338043276356,265324728460,14235868816,79978807308,688058537880,265161049164,1594125649,298657199404,161915038980,-94910031085,13329801116,3907886008,125610617800,837403756]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr170,lpb21a135e0dr172],[4,9499042828,1143621076,604563020,10689872708,7069097260,8374042360,837404048,4704635724,36286511606,4187520034,93772097,5581696132,16749078180,-5582943005,784105948,2791346920,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr165,lpb21a135e0dr166],[500,1187380353500,142952634500,75570377500,833871459540,492938382420,1214251075820,376771971720,104675506000,588079465500,3838101934250,1221152020750,11721512125,2595997401460,-697867875625,98013243500,11166385388,23725451112]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr170,lpb21a135e0dr173],[12,28497128484,3430863228,1813689060,29278271204,15624597940,27913474000,2512212144,14113907172,106068187898,15353907022,281316291,13953741476,50247234540,-16748829015,2352317844,5582693840,139567346]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr170,lpb21a135e0dr174],[12,28497128484,3430863228,1813689060,26486924284,15624597940,33496167840,2512212144,14113907172,100485494058,20936600862,281316291,8371047636,55829928380,-16748829015,2352317844,2791346920,69783673]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr175,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr109,lpb21a135e0dr125,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr176,lpb21a135e0dr177],[4,9499042828,1143621076,604563020,1488408436,837404048,4704635724,34654081568,1870190724,5819950072,3200,7898522588,93772097,19540428300,-5582943005,784105948,4187018780,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr121,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr163],[4,9499042828,1143621076,604563020,11166385388,7898525788,12653786516,8373044652,837404048,4704635724,2791346920,30704815474,9769216166,93772097,27914465860,-5582943005,784105948,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr164],[4,9499042828,1143621076,604563020,7898525788,7069097260,8374042360,837404048,4704635724,2791346920,36286511606,4187520034,93772097,5581696132,16749078180,-5582943005,784105948,279134692]⟩]
private theorem lpb21a135e0dk10:FQ.allOk 17 lpb21a135e0dc10=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc11:List FQ.C:=[⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr109,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr178,lpb21a135e0dr179],[44,104489471108,12579831836,6650193220,80104238318,138171690140,9211444528,51750992964,345517610431,99696737609,15153586110,1031493067,187847162,206570635340,-61412373055,8625165428,837404076,2233077536]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr167],[12,28497128484,3430863228,1813689060,23695577364,15624597940,27913474000,2512212144,14113907172,5582693840,106068187898,15353907022,281316291,13953741476,50247234540,-16748829015,2352317844,139567346]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr158,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr110,lpb21a135e0dr154,lpb21a135e0dr155,lpb21a135e0dr135,lpb21a135e0dr168],[12,28497128484,3430863228,1813689060,23695577364,15624597940,33496167840,2512212144,14113907172,2791346920,100485494058,20936600862,281316291,8371047636,55829928380,-16748829015,2352317844,69783673]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr120,lpb21a135e0dr10,lpb21a135e0dr63,lpb21a135e0dr122,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr109,lpb21a135e0dr125,lpb21a135e0dr127,lpb21a135e0dr128,lpb21a135e0dr135,lpb21a135e0dr180,lpb21a135e0dr179],[20,47495214140,5718105380,3022815100,34612760370,7441994180,64898823890,4187020240,23523178620,155964011655,46406146545,4879868570,468860485,97702125500,-27914715025,3920529740,418702038,976971422]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr153,lpb21a135e0dr181,lpb21a135e0dr125,lpb21a135e0dr182,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr183,lpb21a135e0dr139,lpb21a135e0dr156,lpb21a135e0dr157],[340,807418640380,97207791460,1074723252780,1877356127500,71179344080,399894036540,39080849648,41860239960,1451465548420,16575,415191687055,51387856700,66649005580,1493325788380,3153498125980,3289595825544,8372047992]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr184,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr139,lpb21a135e0dr185,lpb21a135e0dr186],[12,28497128484,3430863228,90439637064,16158940596,14795135420,17307347564,14113907172,92114446422,1674808152,29307648498,18143257649,32797081313,1813689060,2352317844,43547963836,143471248360,72573028256]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr139,lpb21a135e0dr185,lpb21a135e0dr186,lpb21a135e0dr169],[12,28497128484,3430863228,87927424836,42955871028,11445519116,13957731260,14113907172,92114446422,29307648498,18143257649,32797081313,1813689060,2352317844,56946429052,170268178792,72573028256,837404076]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr139,lpb21a135e0dr185,lpb21a135e0dr186,lpb21a135e0dr178],[4,9499042828,1143621076,29309141612,11527276756,4745622012,5583026060,4704635724,30704815474,9769216166,7676038253,12560646141,604563020,784105948,15260347124,61408304464,19538764552,279134692]⟩,⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr105,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr125,lpb21a135e0dr133,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr139,lpb21a135e0dr185,lpb21a135e0dr186,lpb21a135e0dr180],[12,28497128484,3430863228,87927424836,26207789508,17028212956,19540425100,14113907172,92114446422,29307648498,23725951489,38379775153,1813689060,2352317844,34615653692,181433566472,61407640576,837404076]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr190,lpb21a135e0dr191,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr192,lpb21a135e0dr193],[2,4749521414,571810538,302281510,15352407296,23025121322,18796225682,5583192170,418702024,2352317862,279134692,15352407737,4884608083,6934860048,10463551450,392052974,9769216166]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr195,lpb21a135e0dr196,lpb21a135e0dr197,lpb21a135e0dr193],[12,28497128484,3430863228,1813689060,160226260508,84831018376,8654172196,11166384340,14113907172,1674808152,92114446422,29307648498,63941928968,85114077380,68111816732,2791596085,2352317844,69781681336]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr198,lpb21a135e0dr116,lpb21a135e0dr195,lpb21a135e0dr199,lpb21a135e0dr200,lpb21a135e0dr201,lpb21a135e0dr114,lpb21a135e0dr197],[12,1813689060,116396735980,154612699712,8654172196,11166384340,14113907172,1674808152,92114446422,29307648498,28497128484,3174303030,68111816732,25952156808,43829524528,-2791596085,3430863228,2352317844]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr175,lpb21a135e0dr123,lpb21a135e0dr202,lpb21a135e0dr203,lpb21a135e0dr204,lpb21a135e0dr205,lpb21a135e0dr206,lpb21a135e0dr207,lpb21a135e0dr142],[6,14248564242,40000008880,23611346954,7118682183,8374788255,7056953586,837404076,46057223211,6057213008,14653824249,1230,11625217745,27224642646,1715431614,906844530,1176158922,43250441490]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr202,lpb21a135e0dr208,lpb21a135e0dr204,lpb21a135e0dr205,lpb21a135e0dr206,lpb21a135e0dr207,lpb21a135e0dr143,lpb21a135e0dr145,lpb21a135e0dr209],[3,7124282121,5583190610,21625220745,2163543049,2791596085,3528476793,418702038,30355523730,615,-2791596085,13612321323,857715807,453422265,588079461,17027954183,14653824249,17445420334]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr210,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr139,lpb21a135e0dr213,lpb21a135e0dr214],[36,85491385452,10292589684,206561649992,259502648940,25962516588,33499153020,42341721516,5024424456,276343339266,87922945494,23784493204,-8374788255,5441067180,7056953532,204335450196,69781681336,6317048677]⟩]
private theorem lpb21a135e0dk11:FQ.allOk 17 lpb21a135e0dc11=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc12:List FQ.C:=[⟨[lpb21a135e0dr101,lpb21a135e0dr102,lpb21a135e0dr119,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr105,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr215,lpb21a135e0dr125,lpb21a135e0dr216,lpb21a135e0dr134,lpb21a135e0dr135,lpb21a135e0dr217,lpb21a135e0dr139,lpb21a135e0dr218,lpb21a135e0dr219,lpb21a135e0dr220],[4,9499042828,1143621076,39162607952,837404048,4704635724,558269384,30704815474,9769216166,11166384340,195,4884608083,604563020,784105948,41871201012,37592451364,11166384340,11166384340,11166385940]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr222,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr224,lpb21a135e0dr225,lpb21a135e0dr226],[20,47495214140,5718105380,3022815100,153524072960,74386456964,49304228564,37684180772,41871201012,23523178620,2791346920,184240256528,18129901672,20477452772,13527639832,48814553852,6977620081,3920529740,69781681336]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr222,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr227,lpb21a135e0dr197,lpb21a135e0dr226],[20,47495214140,5718105380,3022815100,153524072960,74386456964,49304228564,37684180772,41871201012,23523178620,2791346920,184240256528,18129901672,20477452772,6550019751,48814553852,6977620081,3920529740,69781681336]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr228,lpb21a135e0dr123,lpb21a135e0dr229,lpb21a135e0dr198,lpb21a135e0dr116,lpb21a135e0dr195,lpb21a135e0dr199,lpb21a135e0dr200,lpb21a135e0dr230,lpb21a135e0dr231,lpb21a135e0dr197],[4,1143621076,604563020,58526091328,58890439028,837404048,4704635724,31542219550,558269384,8931812090,558269384,9499042828,3822614787,37034181980,8650718936,8654635860,17865616948,3908134853,784105948]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr195,lpb21a135e0dr208,lpb21a135e0dr114,lpb21a135e0dr233,lpb21a135e0dr234,lpb21a135e0dr235,lpb21a135e0dr236],[6,14248564242,80113130254,42415509188,4327086098,5583192170,7056953586,837404076,46057223211,14653824249,21852455982,42557038690,34055908366,-5583192170,1715431614,906844530,16538575804,1176158922,17445420334]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr190,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr208,lpb21a135e0dr237,lpb21a135e0dr238,lpb21a135e0dr115,lpb21a135e0dr239,lpb21a135e0dr236],[6,14248564242,46057221888,42415509188,34055908366,4327086098,5583192170,7056953586,837404076,46057223211,14653824249,11097061250,42557038690,-5583192170,17445420334,1715431614,906844530,1176158922,17445420334]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr240,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr208,lpb21a135e0dr241,lpb21a135e0dr233,lpb21a135e0dr242,lpb21a135e0dr243,lpb21a135e0dr236],[3,7124282121,23028610944,4179800411,2163543049,2791596085,3528476793,418702038,30355523730,2374129934,17027954183,1395798950,21278519345,-2791596085,857715807,453422265,7411572095,588079461,8722710167]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr244,lpb21a135e0dr202,lpb21a135e0dr195,lpb21a135e0dr208,lpb21a135e0dr241,lpb21a135e0dr233,lpb21a135e0dr245,lpb21a135e0dr246,lpb21a135e0dr236,lpb21a135e0dr247],[6,80113130254,42415509188,4327086098,5583192170,7056953586,837404076,46057223211,14653824249,14248564242,3833100838,34055908366,-5583192170,1715431614,906844530,6922297548,1176158922,17445420334,12470826346]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr109,lpb21a135e0dr202,lpb21a135e0dr208,lpb21a135e0dr248,lpb21a135e0dr233,lpb21a135e0dr245,lpb21a135e0dr246,lpb21a135e0dr249,lpb21a135e0dr250,lpb21a135e0dr251],[12,56388670806,50775110010,8654172196,11166384340,14113907172,1674808152,109977332907,11444762013,35725772970,14652540696,-11166384340,34055908366,1813689060,13844595096,2352317844,3430863228,6518324748,-28497128484]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr175,lpb21a135e0dr123,lpb21a135e0dr244,lpb21a135e0dr202,lpb21a135e0dr203,lpb21a135e0dr233,lpb21a135e0dr246,lpb21a135e0dr249,lpb21a135e0dr250,lpb21a135e0dr252,lpb21a135e0dr142],[6,40000008880,23611346954,7118682183,8374788255,7056953586,837404076,46057223211,6057213008,14653824249,14248564242,3654,11625217745,906844530,1176158922,1715431614,3259162374,-6922297548,43250441490]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr244,lpb21a135e0dr202,lpb21a135e0dr208,lpb21a135e0dr233,lpb21a135e0dr246,lpb21a135e0dr249,lpb21a135e0dr250,lpb21a135e0dr252,lpb21a135e0dr143,lpb21a135e0dr145,lpb21a135e0dr209],[3,5583190610,21625220745,2163543049,2791596085,3528476793,418702038,30355523730,7124282121,1827,-2791596085,453422265,588079461,857715807,1629581187,-3461148774,17027954183,14653824249,17445420334]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr132,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr109,lpb21a135e0dr244,lpb21a135e0dr202,lpb21a135e0dr208,lpb21a135e0dr248,lpb21a135e0dr233,lpb21a135e0dr246,lpb21a135e0dr249,lpb21a135e0dr250,lpb21a135e0dr253],[12,56388670806,50775110010,8654172196,11166384340,14113907172,1674808152,109977332907,11444762013,35725772970,14652533388,27689197500,-11166384340,34055908366,1813689060,2352317844,3430863228,6518324748,13844595096]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr254,lpb21a135e0dr255,lpb21a135e0dr256,lpb21a135e0dr257,lpb21a135e0dr114,lpb21a135e0dr197],[4,9499042828,604563020,20704811592,2407560636,4769214666,19162601952,4704635724,558269384,30704815474,9769216166,1058101010,11388673568,10000003000,4064406994,-14769217666,2208405415,1143621076,784105948]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr254,lpb21a135e0dr256,lpb21a135e0dr258,lpb21a135e0dr259],[20,47495214140,5718105380,3022815100,111652871948,32515255952,7433027552,79555381784,23523178620,2791346920,184240256528,18129901672,20477452772,16117958029,48814553852,41871201012,-69781681336,6977620081,3920529740]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr137,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr260,lpb21a135e0dr261,lpb21a135e0dr262,lpb21a135e0dr114,lpb21a135e0dr263,lpb21a135e0dr264],[20,47495214140,111652871948,32515255952,7433027552,79555381784,23523178620,2791346920,184240256528,18129901672,20477452772,29642847648,48814553852,41871201012,-69781681336,6977620081,5718105380,3022815100,3920529740]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr190,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr222,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr256,lpb21a135e0dr265,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr266],[20,47495214140,5718105380,153524072960,20477452772,69781681336,37684180772,41871201012,23523178620,2791346920,153524077370,48846080830,367288587,48814553852,-69781681336,6977620081,3022815100,3920529740,94863909736]⟩]
private theorem lpb21a135e0dk12:FQ.allOk 18 lpb21a135e0dc12=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc13:List FQ.C:=[⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr108,lpb21a135e0dr123,lpb21a135e0dr267,lpb21a135e0dr268,lpb21a135e0dr210,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr269,lpb21a135e0dr139,lpb21a135e0dr270],[6,14248564242,1715431614,30704813552,26500864980,15493470438,7056953586,837404076,92114446422,60711047460,8374788255,-8374788255,-3480174026,906844530,1176158922,6977620081,22889524026,587575432]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr117,lpb21a135e0dr268,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr139,lpb21a135e0dr271,lpb21a135e0dr272],[30,71242821210,8577158070,225070926524,216252207450,21635430490,27915960850,35284767930,4187020380,230286116055,73269121245,38330990110,-87227101670,3598448564,4534222650,5880794610,170279541830,42309755106,44917346564]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr222,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr117,lpb21a135e0dr256,lpb21a135e0dr265,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr269,lpb21a135e0dr139,lpb21a135e0dr266],[2,4749521414,571810538,14985118709,6317048677,3548044925,3966746949,2352317862,279134692,15352407737,4884608083,4293793646,-6317048677,587575432,302281510,392052974,367288587,2929237886,8099765153]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr117,lpb21a135e0dr268,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr139,lpb21a135e0dr273,lpb21a135e0dr274],[12,28497128484,3430863228,22332762440,86500882980,8654172196,11166384340,14113907172,1674808152,92114446422,29307648498,15332396044,-34890840668,-2791596085,1813689060,2352317844,68111816732,21154877553,34890840668]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr221,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr117,lpb21a135e0dr254,lpb21a135e0dr256,lpb21a135e0dr265,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr139,lpb21a135e0dr275],[20,47495214140,5718105380,111652871948,32515255952,27910480324,79555381784,23523178620,2791346920,153524077370,48846080830,48814553852,41871201012,-69781681336,6977620081,3022815100,3920529740,20477452772,367288587]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr268,lpb21a135e0dr210,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr143,lpb21a135e0dr276,lpb21a135e0dr145,lpb21a135e0dr277,lpb21a135e0dr270],[4,9499042828,1143621076,16747747588,39162607952,837404048,4704635724,558269384,40474031640,11166384340,12568396436,-2791596085,604563020,784105948,37592451364,11166384340,19538432332,13957067004,1322248983]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr228,lpb21a135e0dr195,lpb21a135e0dr268,lpb21a135e0dr210,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr143,lpb21a135e0dr276,lpb21a135e0dr145,lpb21a135e0dr278,lpb21a135e0dr272],[4,9499042828,1143621076,44746300532,837404048,4704635724,40474031640,558269384,22890043484,-8652677398,844406968,-3908134853,604563020,784105948,14702407880,17307347564,19538432332,15984434325,26518294346]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr194,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr117,lpb21a135e0dr268,lpb21a135e0dr211,lpb21a135e0dr115,lpb21a135e0dr212,lpb21a135e0dr143,lpb21a135e0dr276,lpb21a135e0dr145,lpb21a135e0dr273],[20,47495214140,5718105380,153524072960,74386456964,37684180772,41871201012,23523178620,2791346920,202370158200,48814553852,-69781681336,6977620081,3022815100,3920529740,20477452772,-69781681336,97692161660,367288587]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr190,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr240,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr156,lpb21a135e0dr282],[36,85491385452,5441067180,132579989540,59272166176,7536636432,42341721516,20917145616,34894833604,17902928154,118641219508,346150947200,55811979220,381084872244,-75368609325,10292589684,7056953532,273826644552,5024424456]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr195,lpb21a135e0dr268,lpb21a135e0dr210,lpb21a135e0dr283,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr284,lpb21a135e0dr285,lpb21a135e0dr278,lpb21a135e0dr286],[20,47495214140,3022815100,1012819262284,1885553917644,4187020240,23523178620,153524077370,48846080830,1668775846084,655956573400,1402661955620,-265174225445,5718105380,3920529740,404740328380,25121624502,158814588410,47451902084]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr287,lpb21a135e0dr288,lpb21a135e0dr278,lpb21a135e0dr139,lpb21a135e0dr289],[84,199479899388,12695823420,165869041548,17585485008,98797350204,644801124954,205153539486,51673791936,201058675448,576567180196,-117241803105,24016042596,16466224908,210598296420,5861828532,2694642146,578843182224,57310240552]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr287,lpb21a135e0dr290,lpb21a135e0dr214,lpb21a135e0dr139,lpb21a135e0dr291],[4,9499042828,604563020,8414917556,27996223612,837404048,4704635724,30704815474,9769216166,-2790682664,12568396436,-2791596085,1143621076,784105948,19581303976,558269384,1732581654,18011147388,5624236972]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr268,lpb21a135e0dr292,lpb21a135e0dr210,lpb21a135e0dr283,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr285,lpb21a135e0dr278,lpb21a135e0dr143,lpb21a135e0dr276,lpb21a135e0dr145],[12,28497128484,1813689060,92114443776,29280263972,2512212144,14113907172,121422094920,13958727368,53036588692,82366740028,-16748829015,3430863228,2352317844,837404076,384948878,-99369000676,5584686608,58615296996]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr287,lpb21a135e0dr288,lpb21a135e0dr273],[12,28497128484,1813689060,33553915832,11528208760,23695577364,2512212144,14113907172,92114446422,29307648498,13958727368,23756324720,82366740028,-16748829015,3430863228,2352317844,29280263972,837404076,384948878]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr108,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr287,lpb21a135e0dr288,lpb21a135e0dr293],[28,66493299796,4231941140,19586160068,5861828336,32932450068,283318221480,29100015224,55289680516,12639476090,44311625900,31948900264,180447798024,-39080601035,8005347532,5488741636,80061877976,1953942844,35223786124]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr117,lpb21a135e0dr256,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr294,lpb21a135e0dr139,lpb21a135e0dr295],[4,9499042828,604563020,41870202272,38604338568,39078857432,837404048,4704635724,30704815474,9769216166,93174543242,65590646940,-41870204352,-5582943005,1143621076,784105948,279134692,43175145204,69784670212]⟩]
private theorem lpb21a135e0dk13:FQ.allOk 18 lpb21a135e0dc13=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc14:List FQ.C:=[⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr296,lpb21a135e0dr294,lpb21a135e0dr139,lpb21a135e0dr297,lpb21a135e0dr270],[12,28497128484,1813689060,88667084272,2512212144,14113907172,92114446422,29307648498,39078857432,108862531536,115858918636,-16748829015,3430863228,2352317844,711778296,837404076,130237213908,25119133956,33107229730]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr294,lpb21a135e0dr139,lpb21a135e0dr289,lpb21a135e0dr298],[30,71242821210,4534222650,179083536736,59238943410,6280530360,35284767930,230286116055,73269121245,76764531950,188040933442,205146952314,-41583360879,8577158070,5880794610,2093510190,323813589030,20162713874,1154846634]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr294,lpb21a135e0dr139,lpb21a135e0dr273,lpb21a135e0dr299],[12,28497128484,1813689060,69785660080,23695577364,2512212144,14113907172,92114446422,29307648498,30705812780,83743397580,73993695376,-16748829015,3430863228,2352317844,837404076,129525435612,8757993530,25119133956]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr279,lpb21a135e0dr300,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr294,lpb21a135e0dr139,lpb21a135e0dr278,lpb21a135e0dr301],[12,28497128484,1813689060,47454087392,23695577364,2512212144,14113907172,92114446422,29307648498,2791346920,16748679516,68410802204,-16748829015,3430863228,2352317844,837404076,129525435612,14340886702,41867813472]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr63,lpb21a135e0dr190,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr195,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr302,lpb21a135e0dr303],[12,28497128484,1813689060,14253825576,40503404444,2512212144,14113907172,92114446422,29307648498,5967642718,86527775224,69782677444,175854857616,127028290748,-25122869775,3430863228,2352317844,41867215476,1674808152]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr63,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr116,lpb21a135e0dr195,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr210,lpb21a135e0dr281,lpb21a135e0dr114,lpb21a135e0dr197,lpb21a135e0dr302,lpb21a135e0dr303],[12,28497128484,1813689060,40503404444,14253825576,2512212144,14113907172,92114446422,29307648498,5967642718,127031179668,69782677444,175854857616,127028290748,-25122869775,3430863228,2352317844,41867215476,1674808152]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr304,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr210,lpb21a135e0dr305,lpb21a135e0dr197],[12,28497128484,3430863228,1813689060,77907453172,12758269512,2512212144,14113907172,93447134832,1674808152,27974960088,888458940,5328873905,12532182452,25624627056,27972223788,55569809596,11724404559,2352317844]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr221,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr107,lpb21a135e0dr304,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr210,lpb21a135e0dr197,lpb21a135e0dr306],[12,28497128484,3430863228,1813689060,77907453172,12758269512,2512212144,14113907172,93447134832,1674808152,27974960088,888458940,17053278464,12532182452,25624627056,27972223788,55569809596,2352317844,11724404559]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr254,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr307,lpb21a135e0dr251,lpb21a135e0dr308],[42,12008021298,6347911710,251778459052,124664137914,108454293066,49398675102,5861828532,413663437896,11313894324,60841916946,190566041218,11998576379,58623517785,-83469705594,24846187809,-124101167876,-99739949694,8233112454]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr198,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr254,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr309,lpb21a135e0dr308],[42,12008021298,6347911710,251778459052,124664137914,108454293066,49398675102,5861828532,413663437896,11313894324,60841916946,99739949694,214927259400,11998576379,58623517785,-83469705594,24846187809,-124101167876,8233112454]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr188,lpb21a135e0dr189,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr28,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr223,lpb21a135e0dr116,lpb21a135e0dr279,lpb21a135e0dr254,lpb21a135e0dr256,lpb21a135e0dr280,lpb21a135e0dr310,lpb21a135e0dr311,lpb21a135e0dr308],[42,12008021298,6347911710,251778459052,124664137914,108454293066,49398675102,5861828532,413663437896,11313894324,60841916946,438768376970,11998576379,58623517785,-83469705594,24846187809,24361218182,99739949694,8233112454]⟩]
private theorem lpb21a135e0dk14:FQ.allOk 18 lpb21a135e0dc14=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc15:List FQ.C:=[⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr312,lpb21a135e0dr313,lpb21a135e0dr263,lpb21a135e0dr314,lpb21a135e0dr315,lpb21a135e0dr235,lpb21a135e0dr316],[10,23747607070,76762036480,35099718362,24652114282,2093510120,11761589310,1395673460,92120128264,9064950836,10238726386,10252629469,24407276926,-27915960850,20935600506,1511407550,2859052690,5863657477,1960264870,8722710167]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr312,lpb21a135e0dr313,lpb21a135e0dr317,lpb21a135e0dr318,lpb21a135e0dr238,lpb21a135e0dr239,lpb21a135e0dr316],[10,23747607070,76762036480,35099718362,24652114282,2093510120,11761589310,1395673460,92120128264,9064950836,10238726386,12679961972,24407276926,-27915960850,20935600506,1511407550,7211302617,2859052690,1960264870,8722710167]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr202,lpb21a135e0dr232,lpb21a135e0dr312,lpb21a135e0dr313,lpb21a135e0dr314,lpb21a135e0dr319,lpb21a135e0dr320,lpb21a135e0dr243,lpb21a135e0dr316],[10,23747607070,76762036480,35099718362,24652114282,2093510120,11761589310,1395673460,92120128264,9064950836,10238726386,19190513445,24407276926,-27915960850,20935600506,2859052690,5863657477,1511407550,1960264870,8722710167]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr102,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr321,lpb21a135e0dr108,lpb21a135e0dr109,lpb21a135e0dr322,lpb21a135e0dr323,lpb21a135e0dr324,lpb21a135e0dr325,lpb21a135e0dr326,lpb21a135e0dr327,lpb21a135e0dr328,lpb21a135e0dr139,lpb21a135e0dr329],[1,2374760707,2114447820,209351012,1176158931,139567346,10118507910,260,2791595565,7676203648,260,205,-2791596085,4537440441,285905269,151140755,196026487,9398112841,2791596085]⟩,⟨[lpb21a135e0dr187,lpb21a135e0dr141,lpb21a135e0dr10,lpb21a135e0dr137,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr175,lpb21a135e0dr123,lpb21a135e0dr153,lpb21a135e0dr244,lpb21a135e0dr202,lpb21a135e0dr312,lpb21a135e0dr313,lpb21a135e0dr314,lpb21a135e0dr317,lpb21a135e0dr245,lpb21a135e0dr330,lpb21a135e0dr316],[1,7388390190,3682659911,2062272587,209351012,1176158931,139567346,9557388976,287813458,561118934,1254123405,2374760707,5193171066,-2791596085,2035997359,285905269,151140755,4470112250,196026487,829098998]⟩]
private theorem lpb21a135e0dk15:FQ.allOk 19 lpb21a135e0dc15=true:=by decide +kernel
@[reducible] private noncomputable def lpb21a135e0dc16:List FQ.C:=[⟨[lpb21a135e0dr187,lpb21a135e0dr10,lpb21a135e0dr104,lpb21a135e0dr113,lpb21a135e0dr106,lpb21a135e0dr107,lpb21a135e0dr321,lpb21a135e0dr108,lpb21a135e0dr109,lpb21a135e0dr322,lpb21a135e0dr331,lpb21a135e0dr323,lpb21a135e0dr324,lpb21a135e0dr332,lpb21a135e0dr333,lpb21a135e0dr249,lpb21a135e0dr334,lpb21a135e0dr335,lpb21a135e0dr139,lpb21a135e0dr329],[1,2114447820,209351012,1176158931,139567346,10118507910,260,2791595565,7676203648,260,2374760707,609,-2791596085,151140755,196026487,285905269,543193729,-1153716258,9398112841,2791596085]⟩]
private theorem lpb21a135e0dk16:FQ.allOk 20 lpb21a135e0dc16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x119gen71br14 {P:ℤ} (hp0:256≤P):Rules53 .a P ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpb21a135e0dk8 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue hmin ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz av hmin ez ezr erz z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d0x3
   ·rcases h.zero66 with d1x0|d1x0|d1x0|d1x0
    ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lpb21a135e0dk2 0 d0x1 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lpb21a135e0dk2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz hz.hw z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut hmin erz z0x0 z0x1 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lpb21a135e0dk2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 ut hmin erz z0x0 z0x1 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ut av ue hmin erz z0x0 z0x1 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f9 lpb21a135e0dk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw z0x0 d1x0)
    ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d1x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lpb21a135e0dk2 0 d0x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin erz z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut ue hmin ezr erz z0x0 z0x1 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d2x0
   ·rcases h.zero67 with d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exact False.elim (FQ.f1 lpb21a135e0dk0 0 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lpb21a135e0dk2 0 d0x1 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin erz z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue hmin erz z0x0 z0x1 d0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut rb hmin ez erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut rb hmin ez erz z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact False.elim (FQ.f5 lpb21a135e0dk3 0 h.q.hv.1 ez kwz d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos av uk hmin z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d3x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 3 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin z0x0 z0x1 z0x2 d0x0 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ay hmin z0x0 z0x1 z0x2 d0x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin ez z0x0 z0x1 z0x2 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut hmin z0x0 z0x1 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ut hmin z0x0 z0x1 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos un ut hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d1x1 d2x0 d2x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpb21a135e0dk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 ut hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 11 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut av cm hmin ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpb21a135e0dk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk hs hX lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg ie hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpb21a135e0dk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpb21a135e0dk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hk hs lmu wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpb21a135e0dk15 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut hmin hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lpb21a135e0dk1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpb21a135e0dk15 4 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 re ut av cm hmin hk hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hmin ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lpb21a135e0dk1 1 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 lpb21a135e0dk16 0 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 9 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut cm hmin hs xmu y d1x0 d1x1 d2x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpb21a135e0dk1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 lpb21a135e0dk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpb21a135e0dk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hmin hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 htri (by decide) (12) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact False.elim (FQ.f10 lpb21a135e0dk7 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hmin hg la high.eq wax0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hmin hg high.eq wax0 wax1 wax2 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hkpe (by decide) (43) with d2x0|d2x0
      ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut la high.eq g0x0 wax1 wax2 d0x0 d1x0 d3x0
       ·exact False.elim (FQ.f10 lpb21a135e0dk7 1 h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so hg ie wax0 d0x0 d2x0 d3x0)
      ·rcases splitMultiple53 hgap (by decide) (40) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpb21a135e0dk4 0 h.q.he.2 wax0 d2x0 d3x0 d4x0)
        ·rcases splitMultiple53 htri (by decide) (13) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact False.elim (FQ.f10 lpb21a135e0dk7 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpb21a135e0dk11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d1x0 d5x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (43) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (18) with d8x0|d8x0
            ·exact False.elim (FQ.f6 lpb21a135e0dk4 1 h.q.he.2 high.eq g0x0 d5x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1 wax2 d1x0 d8x0
     ·rcases splitMultiple53 htri (by decide) (14) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpb21a135e0dk5 0 h.q.he.2 hmin hg high.eq wax0 d1x1 d1x3 d2x0)
      ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0 d3x0
       ·rcases splitMultiple53 hgap (by decide) (40) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
         ·exact False.elim (FQ.f7 lpb21a135e0dk5 1 h.q.he.2 hg wax0 d1x1 d1x3 d2x0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5 d5x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1
    ·rcases splitMultiple53 hrp (by decide) (-44) with d1x0|d1x0
     ·rcases splitMultiple53 hkpe (by decide) (54) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpb21a135e0dk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d0x1 d1x0 d2x0)
      ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lpb21a135e0dk5 2 h.q.he.2 high.eq wax0 d1x0 d2x0 d3x0)
       ·rcases step53 p (853) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 10 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d3x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d6x0 d6x1 d6x5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 un av hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 w (341) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin hg high.eq wax0 wax1 wax2 d0x3 d1x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 0 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 hrp (by decide) (-46) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (17) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpb21a135e0dk4 2 high.eq g0x0 d2x0 d5x0 d6x0)
          ·rcases splitMultiple53 hrp (by decide) (-49) with d7x0|d7x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lpb21a135e0dk6 4 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d2x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.w5 g0x0 wax0 wax1 wax2 d0x3 d1x0 d4x0 d5x0
      ·exact False.elim (FQ.f7 lpb21a135e0dk5 3 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0)
     ·exact False.elim (FQ.f6 lpb21a135e0dk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpb21a135e0dk14 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofA6463x119gen71br14

section ProofsLocalPay71PriceProofA6463x175
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpe49967c818r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpe49967c818r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpe49967c818r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpe49967c818r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpe49967c818r4:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 0)
private noncomputable def lpe49967c818r5:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpe49967c818r6:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpe49967c818r7:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpe49967c818r8:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpe49967c818r9:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lpe49967c818r10:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpe49967c818r11:FQ.R:=.le (.v 1) (.k 359)
private noncomputable def lpe49967c818r12:FQ.R:=.le (.mul (4) (.add (.k 89) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpe49967c818r13:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpe49967c818r14:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpe49967c818r15:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpe49967c818r16:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpe49967c818r17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpe49967c818r18:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpe49967c818r19:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpe49967c818r20:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpe49967c818r21:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpe49967c818r22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpe49967c818r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 256))
private noncomputable def lpe49967c818r24:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lpe49967c818r25:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lpe49967c818r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 256))
private noncomputable def lpe49967c818r27:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpe49967c818r28:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpe49967c818r29:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpe49967c818r30:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 32))
private noncomputable def lpe49967c818r31:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpe49967c818r32:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpe49967c818r33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 256))
private noncomputable def lpe49967c818r34:FQ.R:=.le (.v 3) (.k 180)
private noncomputable def lpe49967c818r35:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpe49967c818r36:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def lpe49967c818r37:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpe49967c818r38:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpe49967c818r39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def lpe49967c818r40:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def lpe49967c818r41:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpe49967c818r42:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpe49967c818r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpe49967c818r44:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpe49967c818r45:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpe49967c818r46:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpe49967c818r47:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpe49967c818r48:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpe49967c818r49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpe49967c818r50:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lpe49967c818r51:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpe49967c818r52:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpe49967c818r53:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpe49967c818r54:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpe49967c818r55:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpe49967c818r56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpe49967c818r57:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpe49967c818r58:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpe49967c818r59:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe49967c818r60:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpe49967c818r61:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpe49967c818r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpe49967c818r63:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpe49967c818r64:FQ.R:=.le (.v 3) (.add (.add (.mul (2) (.v 4)) (.v 2)) (.k 1))
private noncomputable def lpe49967c818r65:FQ.R:=.le (.v 5) (.add (.v 4) (.v 2))
private noncomputable def lpe49967c818r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 5))) (.k 256)
private noncomputable def lpe49967c818r67:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 7)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 5))) (.v 3)) (.v 0)))) (.mul (15) (.sub (.k 1) (.v 0)))) (.mul (42) (.v 2))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 0))) (.v 1)) (.mul (2) (.v 2)))))
private noncomputable def lpe49967c818r68:FQ.R:=.le (.v 7) (.k 351)
private noncomputable def lpe49967c818r69:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpe49967c818r70:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpe49967c818r71:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpe49967c818r72:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe49967c818r73:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpe49967c818r74:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpe49967c818r75:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpe49967c818r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpe49967c818r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpe49967c818r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpe49967c818r79:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpe49967c818r80:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpe49967c818r81:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpe49967c818r82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpe49967c818r83:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpe49967c818r84:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lpe49967c818r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpe49967c818r86:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpe49967c818r87:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpe49967c818r88:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 5))
private noncomputable def lpe49967c818r89:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpe49967c818r90:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lpe49967c818r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpe49967c818r92:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 6))) (.v 3)) (.v 5))) (.mul (4) (.v 8))) (.mul (10) (.v 0))) (.mul (48) (.v 4))) (.k 28)) (.v 9)
private noncomputable def lpe49967c818r93:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 1) (.v 5))
private noncomputable def lpe49967c818r94:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 0))) (.mul (4) (.k 88))
private noncomputable def lpe49967c818r95:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def lpe49967c818r96:FQ.R:=.le (.v 9) (.k 283)
private noncomputable def lpe49967c818r97:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lpe49967c818r98:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (10182116803) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (8000) (.v 3))) (.mul (20091064901) (.sub (.v 4) (.v 5)))) (.mul (-20091056901) (.v 6))) (.mul (883298192) (.sub (.add (.sub (.v 7) (.v 8)) (.mul (2) (.v 9))) (.mul (2) (.v 5))))) (.mul (2048360083) (.v 10))) (.mul (1715912579) (.v 11))) (.mul (740547820) (.v 9))) (.mul (1518340946) (.v 12))) (.mul (679118502) (.v 13))) (.mul (2248206590) (.v 14))) (.mul (227595565) (.v 15))) (.k 0)
private noncomputable def lpe49967c818r99:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpe49967c818r100:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpe49967c818r101:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpe49967c818r102:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpe49967c818r103:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpe49967c818r104:FQ.R:=.le (.sub (.v 7) (.v 8)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpe49967c818r105:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpe49967c818r106:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpe49967c818r107:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 8))
private noncomputable def lpe49967c818r108:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpe49967c818r109:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 16)) (.v 0))
private noncomputable def lpe49967c818r110:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 16)) (.k 0)
private noncomputable def lpe49967c818r111:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpe49967c818r112:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpe49967c818r113:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpe49967c818r114:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def lpe49967c818r115:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lpe49967c818r116:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpe49967c818r117:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpe49967c818r118:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpe49967c818r119:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0))) (.v 7)) (.v 6)) (.v 11)
private noncomputable def lpe49967c818r120:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpe49967c818r121:FQ.R:=.le (.sub (.mul (2) (.v 16)) (.mul (2) (.v 0))) (.v 7)
private noncomputable def lpe49967c818r122:FQ.R:=.le (.v 16) (.add (.v 4) (.v 0))
private noncomputable def lpe49967c818r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 256)
private noncomputable def lpe49967c818r124:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lpe49967c818r125:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 11)
private noncomputable def lpe49967c818r126:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpe49967c818r127:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def lpe49967c818r128:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 7))) (.k 2)) (.mul (3) (.add (.add (.v 11) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpe49967c818r129:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpe49967c818r130:FQ.R:=.le (.v 7) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpe49967c818r131:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpe49967c818r132:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lpe49967c818r133:FQ.R:=.le (.v 3) (.sub (.v 7) (.mul (2) (.v 16)))
private noncomputable def lpe49967c818r134:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpe49967c818r135:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 16))) (.mul (2) (.v 7))
private noncomputable def lpe49967c818r136:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r137:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpe49967c818r138:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpe49967c818r140:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul (2) (.k 42))
private noncomputable def lpe49967c818r141:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpe49967c818r142:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def lpe49967c818r143:FQ.R:=.le (.add (.k 351) (.k 1)) (.v 11)
private noncomputable def lpe49967c818r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.add (.v 7) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 16)))))
private noncomputable def lpe49967c818r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 16)))))
private noncomputable def lpe49967c818r146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 7))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpe49967c818r147:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 7)) (.mul (12) (.v 16))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpe49967c818r148:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 11)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 7)) (.mul (20) (.v 16))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpe49967c818r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.v 7) (.k 3)) (.mul (4) (.v 16))))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 7))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 7))) (.k 3)))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r151:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 7))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 7)) (.mul (12) (.v 16))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r152:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.v 7)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 7))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 7)) (.mul (5) (.v 16))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r153:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 16))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 11) (.mul (8) (.v 9))) (.mul (4) (.v 5))))
private noncomputable def lpe49967c818r154:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def lpe49967c818r155:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpe49967c818r156:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 7)
private noncomputable def lpe49967c818r157:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpe49967c818r158:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 16)) (.v 0))
private noncomputable def lpe49967c818r159:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.neg (.k 256))
private noncomputable def lpe49967c818r160:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lpe49967c818r161:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def lpe49967c818r162:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r163:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpe49967c818r164:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpe49967c818r165:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 16))
private noncomputable def lpe49967c818r166:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpe49967c818r167:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpe49967c818r168:FQ.R:=.le (.v 16) (.neg (.k 1))
private noncomputable def lpe49967c818r169:FQ.R:=.le (.mul (2) (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r170:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpe49967c818r171:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpe49967c818r172:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpe49967c818r173:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul (-2) (.k 256))
private noncomputable def lpe49967c818r174:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 15)
private noncomputable def lpe49967c818r175:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (10182116803) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (8000) (.v 3))) (.mul (20091064901) (.sub (.v 4) (.v 5)))) (.mul (-20091056901) (.v 6))) (.mul (883298192) (.sub (.add (.sub (.v 7) (.v 8)) (.mul (2) (.v 9))) (.mul (2) (.v 5))))) (.mul (2048360083) (.v 10))) (.mul (5000) (.v 6))) (.mul (1715912579) (.v 11))) (.mul (740547820) (.v 9))) (.mul (-12875021252) (.v 12))) (.mul (1518340946) (.v 13))) (.mul (679118502) (.v 14))) (.mul (2248206590) (.v 15))) (.mul (227595565) (.v 16))) (.k 0)
private noncomputable def lpe49967c818r176:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lpe49967c818r177:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpe49967c818r178:FQ.R:=.le (.sub (.v 12) (.k 256)) (.v 10)
private noncomputable def lpe49967c818r179:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def lpe49967c818r180:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpe49967c818r181:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))))) (.v 16)
private noncomputable def lpe49967c818r182:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 17))
private noncomputable def lpe49967c818r183:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r184:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r185:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (2) (.k 256))
private noncomputable def lpe49967c818r186:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.k 34)) (.mul (31) (.v 0))) (.v 7)) (.v 6)) (.v 11)
private noncomputable def lpe49967c818r187:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def lpe49967c818r188:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r189:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe49967c818r190:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 17))
private noncomputable def lpe49967c818r191:FQ.R:=.eq (.v 12) (.k 256)
private noncomputable def lpe49967c818r192:FQ.R:=.le (.mul (4) (.k 256)) (.v 14)
private noncomputable def lpe49967c818r193:FQ.R:=.le (.mul (3) (.k 256)) (.v 15)
private noncomputable def lpe49967c818r194:FQ.R:=.le (.mul (15) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r195:FQ.R:=.le (.sub (.sub (.mul (2) (.v 17)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpe49967c818r196:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe49967c818r197:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 11)
private noncomputable def lpe49967c818r198:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpe49967c818r199:FQ.R:=.le (.mul (3) (.v 17)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpe49967c818r200:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r201:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 17)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def lpe49967c818r202:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 17)
private noncomputable def lpe49967c818r203:FQ.R:=.eq (.v 17) (.sub (.add (.mul (2) (.v 12)) (.v 7)) (.v 4))
private noncomputable def lpe49967c818r204:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpe49967c818r205:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (3) (.k 256))
private noncomputable def lpe49967c818r206:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r207:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def lpe49967c818r208:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpe49967c818r209:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r210:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (4) (.k 256))
private noncomputable def lpe49967c818r211:FQ.R:=.le (.neg (.k 256)) (.v 15)
private noncomputable def lpe49967c818r212:FQ.R:=.le (.mul (3) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (5) (.k 256))
private noncomputable def lpe49967c818r214:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r215:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def lpe49967c818r216:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def lpe49967c818r217:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def lpe49967c818r218:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 7) (.v 0))) (.v 6))
private noncomputable def lpe49967c818r219:FQ.R:=.le (.v 17) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpe49967c818r220:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (6) (.k 256))
private noncomputable def lpe49967c818r221:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpe49967c818r222:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpe49967c818r223:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r224:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpe49967c818r225:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpe49967c818r226:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpe49967c818r227:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 88))
private noncomputable def lpe49967c818r228:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpe49967c818r229:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def lpe49967c818r230:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpe49967c818r231:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 9)
private noncomputable def lpe49967c818r232:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 89))
private noncomputable def lpe49967c818r233:FQ.R:=.le (.add (.k 359) (.k 1)) (.v 9)
private noncomputable def lpe49967c818r234:FQ.R:=.le (.mul (5) (.v 17)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpe49967c818r235:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r236:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 7))
private noncomputable def lpe49967c818r237:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 7)))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r238:FQ.R:=.le (.v 11) (.k 798)
private noncomputable def lpe49967c818r239:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 11)
private noncomputable def lpe49967c818r240:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def lpe49967c818r241:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe49967c818r242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r243:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lpe49967c818r244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 7)))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r245:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 7))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 11))
private noncomputable def lpe49967c818r246:FQ.R:=.le (.v 3) (.k 220)
private noncomputable def lpe49967c818r247:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 104))
private noncomputable def lpe49967c818r248:FQ.R:=.le (.add (.k 220) (.k 1)) (.v 3)
private noncomputable def lpe49967c818r249:FQ.R:=.le (.v 11) (.k 324)
private noncomputable def lpe49967c818r250:FQ.R:=.le (.v 7) (.k 68)
private noncomputable def lpe49967c818r251:FQ.R:=.le (.add (.k 324) (.k 1)) (.v 11)
private noncomputable def lpe49967c818r252:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 7)
private noncomputable def lpe49967c818r253:FQ.R:=.le (.mul (2) (.add (.k 104) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe49967c818r254:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 17)) (.k 1)) (.v 6)) (.v 7)) (.k 0)
private noncomputable def lpe49967c818r255:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 11)
private noncomputable def lpe49967c818r256:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r257:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 17))) (.v 7)) (.v 6))) (.mul (18) (.v 9))) (.mul (10) (.v 5))) (.v 11)
private noncomputable def lpe49967c818r258:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r259:FQ.R:=.eq (.v 12) (.mul (2) (.k 256))
private noncomputable def lpe49967c818r260:FQ.R:=.eq (.v 10) (.v 12)
private noncomputable def lpe49967c818r261:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r262:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (9) (.k 256))
private noncomputable def lpe49967c818r263:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (10) (.k 256))
private noncomputable def lpe49967c818r264:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def lpe49967c818r265:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r266:FQ.R:=.eq (.v 12) (.mul (3) (.k 256))
private noncomputable def lpe49967c818r267:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 10))
private noncomputable def lpe49967c818r268:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (15) (.k 256))
private noncomputable def lpe49967c818r269:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul (16) (.k 256))
private noncomputable def lpe49967c818r270:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 17)))
private noncomputable def lpe49967c818r271:FQ.R:=.le (.mul (4) (.k 256)) (.v 12)
private noncomputable def lpe49967c818r272:FQ.R:=.le (.mul (4) (.k 256)) (.v 10)
private noncomputable def lpe49967c818r273:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def lpe49967c818r274:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 7) (.mul (2) (.v 12))) (.v 17)) (.v 4))) (.v 18)
private noncomputable def lpe49967c818r275:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lpe49967c818r276:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def lpe49967c818r277:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lpe49967c818r278:FQ.R:=.le (.v 18) (.mul (3) (.k 256))
private noncomputable def lpe49967c818r279:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def lpe49967c818r280:FQ.R:=.le (.mul (7) (.k 256)) (.v 16)
private noncomputable def lpe49967c818r281:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 14)
private noncomputable def lpe49967c818r282:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 256))) (.v 15)
private noncomputable def lpe49967c818r283:FQ.R:=.le (.mul (2) (.k 256)) (.v 12)
private noncomputable def lpe49967c818r284:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lpe49967c818r285:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 12)) (.k 256))
private noncomputable def lpe49967c818r286:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def lpe49967c818r287:FQ.R:=.le (.mul (4) (.v 12)) (.v 18)
private noncomputable def lpe49967c818r288:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
@[reducible] private noncomputable def lpe49967c818c0:List FQ.C:=[⟨[lpe49967c818r0,lpe49967c818r1],[1,1]⟩,⟨[lpe49967c818r1,lpe49967c818r0],[1,1]⟩,⟨[lpe49967c818r2,lpe49967c818r3],[1,1]⟩,⟨[lpe49967c818r4,lpe49967c818r1],[1,1]⟩]
private theorem lpe49967c818k0:FQ.allOk 1 lpe49967c818c0=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c1:List FQ.C:=[⟨[lpe49967c818r5,lpe49967c818r6,lpe49967c818r7],[1,1,1]⟩,⟨[lpe49967c818r8,lpe49967c818r9,lpe49967c818r10],[2,1,1]⟩,⟨[lpe49967c818r8,lpe49967c818r11,lpe49967c818r12],[2,1,1]⟩]
private theorem lpe49967c818k1:FQ.allOk 2 lpe49967c818c1=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c2:List FQ.C:=[⟨[lpe49967c818r13,lpe49967c818r14],[1,1]⟩,⟨[lpe49967c818r5,lpe49967c818r15,lpe49967c818r16,lpe49967c818r17],[3,1,1,2]⟩]
private theorem lpe49967c818k2:FQ.allOk 3 lpe49967c818c2=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c3:List FQ.C:=[⟨[lpe49967c818r5,lpe49967c818r18,lpe49967c818r19,lpe49967c818r20,lpe49967c818r21],[3,2,1,1,2]⟩]
private theorem lpe49967c818k3:FQ.allOk 4 lpe49967c818c3=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c4:List FQ.C:=[⟨[lpe49967c818r5,lpe49967c818r22,lpe49967c818r23,lpe49967c818r24,lpe49967c818r25],[4,4,1,4,4]⟩,⟨[lpe49967c818r26,lpe49967c818r27,lpe49967c818r28,lpe49967c818r29,lpe49967c818r30],[1,4,-4,4,4]⟩,⟨[lpe49967c818r31,lpe49967c818r32,lpe49967c818r33,lpe49967c818r34,lpe49967c818r35,lpe49967c818r36],[12,-6,1,10,-6,2]⟩]
private theorem lpe49967c818k4:FQ.allOk 5 lpe49967c818c4=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c5:List FQ.C:=[⟨[lpe49967c818r8,lpe49967c818r37,lpe49967c818r38,lpe49967c818r39,lpe49967c818r40],[4,4,4,1,4]⟩,⟨[lpe49967c818r5,lpe49967c818r41,lpe49967c818r42,lpe49967c818r43,lpe49967c818r44,lpe49967c818r28,lpe49967c818r45],[10,12,-6,1,10,-6,2]⟩,⟨[lpe49967c818r5,lpe49967c818r22,lpe49967c818r46,lpe49967c818r47,lpe49967c818r48,lpe49967c818r49,lpe49967c818r50],[5,3,3,3,4,1,6]⟩,⟨[lpe49967c818r5,lpe49967c818r22,lpe49967c818r46,lpe49967c818r51,lpe49967c818r52,lpe49967c818r53,lpe49967c818r54],[5,3,3,4,1,3,6]⟩,⟨[lpe49967c818r5,lpe49967c818r22,lpe49967c818r55,lpe49967c818r56,lpe49967c818r57,lpe49967c818r58],[2,1,1,1,-3,1]⟩]
private theorem lpe49967c818k5:FQ.allOk 6 lpe49967c818c5=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c6:List FQ.C:=[⟨[lpe49967c818r8,lpe49967c818r22,lpe49967c818r46,lpe49967c818r47,lpe49967c818r59,lpe49967c818r60,lpe49967c818r61,lpe49967c818r62,lpe49967c818r63],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpe49967c818r8,lpe49967c818r22,lpe49967c818r46,lpe49967c818r64,lpe49967c818r65,lpe49967c818r66,lpe49967c818r67,lpe49967c818r68,lpe49967c818r69],[10,52,72,10,60,-10,1,2,40]⟩,⟨[lpe49967c818r8,lpe49967c818r70,lpe49967c818r71,lpe49967c818r47,lpe49967c818r72,lpe49967c818r73,lpe49967c818r74,lpe49967c818r75,lpe49967c818r76],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpe49967c818r8,lpe49967c818r70,lpe49967c818r71,lpe49967c818r47,lpe49967c818r72,lpe49967c818r73,lpe49967c818r74,lpe49967c818r75,lpe49967c818r77],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpe49967c818r8,lpe49967c818r70,lpe49967c818r78,lpe49967c818r79,lpe49967c818r80,lpe49967c818r81,lpe49967c818r82,lpe49967c818r83],[12,8,4,4,12,8,-3,12]⟩]
private theorem lpe49967c818k6:FQ.allOk 8 lpe49967c818c6=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c7:List FQ.C:=[⟨[lpe49967c818r5,lpe49967c818r22,lpe49967c818r46,lpe49967c818r47,lpe49967c818r59,lpe49967c818r73,lpe49967c818r84,lpe49967c818r85,lpe49967c818r86,lpe49967c818r87],[10,14,6,2,2,12,-6,1,10,6]⟩]
private theorem lpe49967c818k7:FQ.allOk 9 lpe49967c818c7=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c8:List FQ.C:=[⟨[lpe49967c818r8,lpe49967c818r88,lpe49967c818r89,lpe49967c818r90,lpe49967c818r91,lpe49967c818r92,lpe49967c818r93,lpe49967c818r94,lpe49967c818r95,lpe49967c818r96,lpe49967c818r97],[2,16,60,56,-10,1,4,4,25,1,7]⟩]
private theorem lpe49967c818k8:FQ.allOk 10 lpe49967c818c8=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c9:List FQ.C:=[⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r8,lpe49967c818r100,lpe49967c818r101,lpe49967c818r102,lpe49967c818r103,lpe49967c818r104,lpe49967c818r105,lpe49967c818r106,lpe49967c818r107,lpe49967c818r108,lpe49967c818r109,lpe49967c818r110,lpe49967c818r111,lpe49967c818r112,lpe49967c818r113],[1,2048360083,10182092803,19817886197,1518340946,1715912579,2507144204,8000,5091058401,8142319715,883306192,14999990500,8000,-8000,679118502,2248206590,227595565]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r8,lpe49967c818r100,lpe49967c818r102,lpe49967c818r103,lpe49967c818r104,lpe49967c818r105,lpe49967c818r106,lpe49967c818r107,lpe49967c818r108,lpe49967c818r109,lpe49967c818r110,lpe49967c818r111,lpe49967c818r112,lpe49967c818r114,lpe49967c818r115],[1,2048360083,10182092803,19817886197,1715912579,2507144204,8000,5091058401,8142319715,883306192,14999990500,8000,-8000,679118502,2248206590,1518340946,227595565]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r119,lpe49967c818r106,lpe49967c818r107,lpe49967c818r120,lpe49967c818r108,lpe49967c818r121,lpe49967c818r122,lpe49967c818r123,lpe49967c818r124,lpe49967c818r125],[1,2048360083,679118502,2248206590,39948715730,37461670183,19817886197,1518340946,1089126528,7700101895,883298192,44171764513,11644951335,4223056783,42230575830,-8446115566,227595565,626786051]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r126,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r121,lpe49967c818r122,lpe49967c818r123,lpe49967c818r124,lpe49967c818r128,lpe49967c818r125],[1,2048360083,679118502,2248206590,42441396466,32281850727,19817886197,1518340946,6192729785,883298192,52884776737,4698535495,9462861087,40463979446,-9898284270,227595565,363042176,626786051]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r123,lpe49967c818r124,lpe49967c818r128,lpe49967c818r132,lpe49967c818r133],[6,12290160498,4074711012,13489239540,283581873774,332003427188,118907317182,9110045676,149132390958,37381770885,5299789152,75196002646,28191212970,-85795652950,1365573390,3431825158,22338905661,205909557480]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r134,lpe49967c818r100,lpe49967c818r101,lpe49967c818r103,lpe49967c818r106,lpe49967c818r107,lpe49967c818r108,lpe49967c818r109,lpe49967c818r123,lpe49967c818r124,lpe49967c818r135,lpe49967c818r136,lpe49967c818r137],[2,4096720166,1358237004,4496413180,15556571883,104670707318,39635772394,3036681892,5014288408,16738106114,1766596384,30226714342,16932408448,-17159129790,455191130,43011181146,1715912579,103181488082]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r119,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r109,lpe49967c818r121,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r138],[2,4096720166,1358237004,4496413180,158090722610,128774419812,39635772394,3036681892,3431825158,21857661285,1766596384,127204264188,30785074812,5198421542,-6863654316,455191130,16843372877,36851672254]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r109,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r139,lpe49967c818r140],[2,4096720166,1358237004,4496413180,237522587291,200545597303,39635772394,3036681892,2931939111,21857661285,14227186679,88954301403,102954770740,-17159129790,455191130,16843372877,1715912579,12460590295]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r120,lpe49967c818r122,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r139,lpe49967c818r141,lpe49967c818r142],[2,4096720166,1358237004,4496413180,120340629872,8863242502,39635772394,3036681892,17159125790,21857661285,103181488082,102954770740,-17159129790,455191130,16843372877,1715912579,28454373358,1766596384]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r100,lpe49967c818r101,lpe49967c818r119,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r109,lpe49967c818r121,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r143,lpe49967c818r138],[14,28677041162,9507659028,31474892260,362605077134,277450406758,21256773244,9714507238,153003628995,12366174688,275174287992,72412835004,22080681926,-19429042476,3186337910,117903610139,14308268868,286578243514]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r103,lpe49967c818r106,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r123,lpe49967c818r124,lpe49967c818r144,lpe49967c818r145],[4,8193440332,2716474008,8992826360,244214452512,154736346936,79271544788,6073363784,65103326392,10028576816,18794173980,3533192768,168511515816,53112409560,-34318259580,910382260,1715913379,1715911779]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r131,lpe49967c818r127,lpe49967c818r109,lpe49967c818r121,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r135,lpe49967c818r146],[2,4096720166,1358237004,4496413180,60874480360,106386659896,135864723472,39635772394,3036681892,21857661285,1766596384,15260965212,34449831774,-17159129790,455191130,16843372877,9397070990,1715912579]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r129,lpe49967c818r134,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r109,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r147],[12,24580320996,8149422024,26978479080,307999438468,660308597148,608489350188,56382425940,237814634364,18220091352,58036924856,131145967710,10599578304,205909605480,-102954778740,2731146780,101060237262,1715912579]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r129,lpe49967c818r134,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r122,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r148],[24,49160641992,16298844048,53956958160,204179665976,496978772376,1216978700376,112764851880,475629268728,36440182704,47437346552,262291935420,21199156608,549092217280,-205909557480,5462293560,202120474524,1715912579]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r103,lpe49967c818r106,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r123,lpe49967c818r124,lpe49967c818r128,lpe49967c818r149],[3,6145080249,2037355506,6744619770,141790936887,134543308979,59453658591,4555022838,40247935899,7521432612,31254748275,2649894576,419886778,48413866065,-22878841720,682786695,571970593,1715912979]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r109,lpe49967c818r121,lpe49967c818r123,lpe49967c818r124,lpe49967c818r132,lpe49967c818r135,lpe49967c818r150],[2,4096720166,1358237004,4496413180,106386659896,119523137777,39635772394,3036681892,21857661285,1766596384,16341585695,15260965212,34449831774,-17159129790,455191130,16843372877,9397070990,1715912579]⟩]
private theorem lpe49967c818k9:FQ.allOk 17 lpe49967c818c9=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c10:List FQ.C:=[⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r123,lpe49967c818r124,lpe49967c818r128,lpe49967c818r132,lpe49967c818r151],[30,61450802490,20373555060,67446197700,1109045032650,1368311929510,594536585910,45550228380,642707176050,186908854425,26498945760,358820883440,140956064850,-205909577480,6827866950,10295473874,111694528305,10295477874]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r101,lpe49967c818r130,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r123,lpe49967c818r124,lpe49967c818r128,lpe49967c818r132,lpe49967c818r152],[12,24580320996,8149422024,26978479080,464208968808,569631640531,237814634364,18220091352,298264781916,74763541770,10599578304,141812440397,56382425940,-85795656950,2731146780,3431824358,44677811322,5147738937]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r119,lpe49967c818r106,lpe49967c818r107,lpe49967c818r120,lpe49967c818r108,lpe49967c818r121,lpe49967c818r122,lpe49967c818r123,lpe49967c818r114,lpe49967c818r115,lpe49967c818r125],[1,2048360083,679118502,2248206590,39948715730,37461670183,19817886197,1089126528,7700101895,883298192,44171764513,11644951335,4223056783,42230575830,-8446115566,1518340946,227595565,626786051]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r126,lpe49967c818r131,lpe49967c818r127,lpe49967c818r120,lpe49967c818r108,lpe49967c818r121,lpe49967c818r122,lpe49967c818r123,lpe49967c818r114,lpe49967c818r115,lpe49967c818r128],[3,6145080249,2037355506,6744619770,194390296855,170179520148,59453658591,22338905661,7521432612,2649894576,231988298178,14095606485,28388583261,46177612218,-17159131790,4555022838,682786695,1715912579]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r71,lpe49967c818r100,lpe49967c818r101,lpe49967c818r119,lpe49967c818r107,lpe49967c818r127,lpe49967c818r153,lpe49967c818r120,lpe49967c818r108,lpe49967c818r121,lpe49967c818r122,lpe49967c818r154,lpe49967c818r115],[12,24580320996,8149422024,26978479080,785437738052,788367622544,237814634364,18220091352,16830234642,7374869847,3224708457,1253572102,871032785900,138667400322,20054943099,237067351626,46196214304,2731146780]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r8,lpe49967c818r100,lpe49967c818r101,lpe49967c818r102,lpe49967c818r126,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r157,lpe49967c818r127,lpe49967c818r120,lpe49967c818r158,lpe49967c818r159,lpe49967c818r160,lpe49967c818r124],[4,8193440332,2716474008,40728403212,79271544788,6073363784,6863650316,20671313576,10028576816,36102567628,3533192768,32000,3533192768,80364227604,80364259604,20091064901,8992826360,910382260]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r8,lpe49967c818r100,lpe49967c818r161,lpe49967c818r102,lpe49967c818r131,lpe49967c818r107,lpe49967c818r159,lpe49967c818r114,lpe49967c818r115,lpe49967c818r132,lpe49967c818r162,lpe49967c818r163],[6,12290160498,4074711012,13489239540,64000,61092668818,118907301182,16000,10295475474,65572983855,5299789152,-4000,9110045676,1365573390,50530118631,120546405406,179999918000]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r8,lpe49967c818r100,lpe49967c818r102,lpe49967c818r103,lpe49967c818r107,lpe49967c818r159,lpe49967c818r114,lpe49967c818r115,lpe49967c818r164,lpe49967c818r35,lpe49967c818r165,lpe49967c818r166,lpe49967c818r167],[4,8193440332,2716474008,8992826360,40728467212,79271544788,6863650316,10028576816,3533192768,20091064901,6073363784,910382260,120546405406,119999988000,40182145802,87430645140,80364227604]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r8,lpe49967c818r100,lpe49967c818r102,lpe49967c818r131,lpe49967c818r107,lpe49967c818r158,lpe49967c818r114,lpe49967c818r115,lpe49967c818r132,lpe49967c818r168,lpe49967c818r162,lpe49967c818r163],[2,4096720166,1358237004,4496413180,16000,20364217606,39635772394,3431825158,21857661285,1766596384,16000,3036681892,455191130,16843372877,16000,40182129802,59999994000]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r8,lpe49967c818r100,lpe49967c818r102,lpe49967c818r103,lpe49967c818r107,lpe49967c818r159,lpe49967c818r114,lpe49967c818r115,lpe49967c818r168,lpe49967c818r35,lpe49967c818r166,lpe49967c818r169],[1,2048360083,679118502,2248206590,16000,10182116803,19817886197,1715912579,2507144204,883298192,-2000,1518340946,227595565,8000,29999997000,21857661285,20091072901]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r118,lpe49967c818r8,lpe49967c818r100,lpe49967c818r161,lpe49967c818r102,lpe49967c818r107,lpe49967c818r159,lpe49967c818r114,lpe49967c818r115,lpe49967c818r170,lpe49967c818r163,lpe49967c818r166,lpe49967c818r162],[3,6145080249,2037355506,6744619770,32000,30546334409,59453650591,8000,5147737737,2649894576,-2000,4555022838,682786695,7521432612,89999959000,65572983855,60273202703]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r102,lpe49967c818r157,lpe49967c818r127,lpe49967c818r159,lpe49967c818r114,lpe49967c818r115,lpe49967c818r163,lpe49967c818r125,lpe49967c818r172,lpe49967c818r87,lpe49967c818r162],[1,2048360083,679118502,2248206590,9401782765,2660676191,19817886197,1089126528,37607171060,883298192,3133930255,1518340946,227595565,29999997000,626786051,22017370285,4017228447,7555343881]⟩,⟨[lpe49967c818r98,lpe49967c818r99,lpe49967c818r116,lpe49967c818r117,lpe49967c818r8,lpe49967c818r100,lpe49967c818r101,lpe49967c818r102,lpe49967c818r126,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r157,lpe49967c818r127,lpe49967c818r120,lpe49967c818r158,lpe49967c818r173,lpe49967c818r174],[4,8193440332,2716474008,8992826360,40728403212,79271544788,6073363784,6863650316,20671313576,10028576816,36102567628,3533192768,32000,3533192768,80364227604,80364259604,20091064901,910382260]⟩]
private theorem lpe49967c818k10:FQ.allOk 17 lpe49967c818c10=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c11:List FQ.C:=[⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r129,lpe49967c818r177,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r155,lpe49967c818r107,lpe49967c818r178,lpe49967c818r179,lpe49967c818r180,lpe49967c818r181],[1,679118502,2248206590,10826648169,18324444518,8142335715,8000,19817886197,1518340946,1715912579,2507144204,21857661285,883298192,2048360083,10826661169,9264403732,227595565]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r155,lpe49967c818r107,lpe49967c818r178,lpe49967c818r179,lpe49967c818r180,lpe49967c818r183,lpe49967c818r184],[3,2037355506,6744619770,32479936507,54973309554,24426975145,59453650591,8000,4555022838,5147737737,7521432612,65572983855,2649894576,6145080249,32479983507,27793219196,2000,682786695]⟩,⟨[lpe49967c818r175,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r155,lpe49967c818r107,lpe49967c818r178,lpe49967c818r179,lpe49967c818r180,lpe49967c818r185,lpe49967c818r112,lpe49967c818r184],[3,6744619770,32479936507,54973309554,24426975145,59453650591,8000,4555022838,5147737737,7521432612,65572983855,2649894576,6145080249,32479983507,27793219196,-2000,2037355506,682786695]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r126,lpe49967c818r131,lpe49967c818r156,lpe49967c818r127,lpe49967c818r178,lpe49967c818r179,lpe49967c818r180,lpe49967c818r187,lpe49967c818r188,lpe49967c818r184],[1,679118502,2248206590,15974385906,15610386917,43011173146,19817886197,1518340946,1715912579,9045740564,2507144204,2599210771,883298192,2048360083,10826661169,2400753416,20590958948,3431827158,227595565]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r104,lpe49967c818r105,lpe49967c818r131,lpe49967c818r189,lpe49967c818r107,lpe49967c818r190,lpe49967c818r191,lpe49967c818r192,lpe49967c818r193,lpe49967c818r194,lpe49967c818r163,lpe49967c818r132],[3,6145080249,59453650591,8000,4555022838,5147737737,23500,29726868294,17513348223,30546287409,2649918076,-8000,38625063756,2037355506,6744619770,682786695,89999959000,9991915611]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r134,lpe49967c818r195,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r105,lpe49967c818r189,lpe49967c818r107,lpe49967c818r190,lpe49967c818r191,lpe49967c818r192,lpe49967c818r193,lpe49967c818r194,lpe49967c818r163,lpe49967c818r170,lpe49967c818r166],[3,6145080249,43000,4000,59453658591,4555022838,5147737737,29726829294,30546326409,2649894576,-8000,38625063756,2037355506,6744619770,682786695,89999991000,7521432612,35026657446]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r157,lpe49967c818r196,lpe49967c818r127,lpe49967c818r190,lpe49967c818r191,lpe49967c818r192,lpe49967c818r193,lpe49967c818r194,lpe49967c818r163,lpe49967c818r197,lpe49967c818r172,lpe49967c818r87],[1,2048360083,16957121646,4894667690,19817886197,1518340946,1089126528,37607171060,7555343881,883298192,12535721020,12875021252,679118502,2248206590,227595565,25105329310,626786051,37128058047,4017228447]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r107,lpe49967c818r198,lpe49967c818r190,lpe49967c818r199,lpe49967c818r191,lpe49967c818r192,lpe49967c818r193,lpe49967c818r194,lpe49967c818r35,lpe49967c818r166,lpe49967c818r200],[3,6145080249,30546373409,59453658591,4555022838,5147737737,7521432612,2649894576,47000,-24000,8000,38625063756,2037355506,6744619770,682786695,89999912000,65572983855,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r201,lpe49967c818r202,lpe49967c818r203,lpe49967c818r185,lpe49967c818r112,lpe49967c818r184],[18,36870481494,40467718620,189558719138,485632607604,186005370478,12561521386,27330137028,30886426422,45128595672,101060237262,15899367456,314530522148,172080215080,280784613056,-273140452342,92320832233,12224133036,4096720170]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r204,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r201,lpe49967c818r203,lpe49967c818r205,lpe49967c818r206,lpe49967c818r207],[12,24580320996,8149422024,26978479080,122185305630,298632028964,115629232728,170441046856,18220091352,20590950948,30085730448,67373491508,10599578304,558943456068,118907317182,-356721855546,59453634591,2731146780,353443615098]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r107,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r205,lpe49967c818r206,lpe49967c818r163,lpe49967c818r208,lpe49967c818r166],[1,2048360083,679118502,2248206590,20091051901,10182116803,19817886197,1518340946,1715912579,2507144204,883290192,8000,8000,12875037252,-2000,227595565,29999997000,20091080901,21857661285]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r186,lpe49967c818r106,lpe49967c818r155,lpe49967c818r127,lpe49967c818r198,lpe49967c818r203,lpe49967c818r191,lpe49967c818r205,lpe49967c818r206,lpe49967c818r209],[11,22531960913,7470303522,24730272490,103170701913,217996748167,16701750406,17991748177,27578586244,883290192,71016279833,311450553968,9716280112,18549413032,10599570304,162824374380,-1766602384,2503551215,238667693751]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r106,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r203,lpe49967c818r210,lpe49967c818r112,lpe49967c818r211,lpe49967c818r212],[10,20483600830,200910519010,21456844426,157996700168,40182161802,15183409460,17159125790,211930404834,25071442040,18724917386,120546405406,8832981920,112342598292,-120546405406,20091060901,6791185020,22482065900,2275955650]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r171,lpe49967c818r204,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r201,lpe49967c818r203,lpe49967c818r213,lpe49967c818r113,lpe49967c818r214,lpe49967c818r163,lpe49967c818r215],[12,24580320996,8149422024,179999921994,54811814128,115629232728,18220091352,20590950948,30085730448,67373491508,10599578304,212055757884,61092700818,-183278006454,30546326409,26978479080,2731146780,48255669220,64370533278]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r156,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r213,lpe49967c818r113,lpe49967c818r214,lpe49967c818r163,lpe49967c818r216],[18,36870481494,12224133036,361638934218,126504093250,328334946944,28387004602,27330137028,30886426422,45128595672,101060237262,15899367456,-85160869806,61428642924,14193466301,40467718620,4096720170,325391690330,219704433208]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r171,lpe49967c818r8,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r155,lpe49967c818r107,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r213,lpe49967c818r113,lpe49967c818r214,lpe49967c818r217],[1,2048360083,679118502,20091051901,18324452518,8142335715,19817886197,1518340946,1715912579,2507144204,21857661285,883290192,8000,8000,12875037252,-2000,2248206590,227595565,20091080901]⟩]
private theorem lpe49967c818k11:FQ.allOk 18 lpe49967c818c11=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c12:List FQ.C:=[⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r219,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r166,lpe49967c818r221,lpe49967c818r222],[169,346172854027,379946913710,15428515153428,3349222767293,256599619874,51420955966,149277394448,2151125465878,9806520355085,5124628661607,13184417438246,-2488524948782,114771026838,38463650485,238568269885,2369393476443,2108881652060,530565709064]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r107,lpe49967c818r198,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r223,lpe49967c818r166,lpe49967c818r221,lpe49967c818r224],[163,333882693529,366457674170,1569640292825,3230315450111,247489574198,272716770390,143977605296,6459639803825,3691221347900,9481071159876,-615203666650,110696315826,37098077095,6976979987,9426879593363,2731515818977,3383619677575,380756585304]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r107,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r166,lpe49967c818r225,lpe49967c818r226],[6,12290160498,13489239540,94627118385,118907317182,9110045676,6534759168,5299789152,274627100385,104552216561,304060136376,267161534020,-50676693396,4074711012,1365573390,3760716306,93538804650,34934854005,265282854532]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r127,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r166,lpe49967c818r163,lpe49967c818r227,lpe49967c818r228,lpe49967c818r229],[6,12290160498,13489239540,19771492833,118907317182,9110045676,5299789152,191682338801,617728576440,545977925188,-102954766740,4074711012,1365573390,10295475474,80469286314,160228489167,26139036672,122613404765,14095606485]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r111,lpe49967c818r186,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r166,lpe49967c818r163,lpe49967c818r227,lpe49967c818r225,lpe49967c818r228,lpe49967c818r16],[234,479316259422,526080342060,355291781364,99135824349,206691776928,6153800221919,19332894912408,17063343910108,-3222149308068,158913729468,53257362210,302387719137,3336573814944,7019999298000,622879132812,739580173383,3063568497119,4637385370098]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r223,lpe49967c818r166,lpe49967c818r163,lpe49967c818r227,lpe49967c818r230,lpe49967c818r21],[4,8193440332,8992826360,27251814044,449455227168,6073363784,3533192768,37851444348,127202973704,24855390493,2716474008,910382260,6863650316,18794141980,53646190876,119999988000,17426024448,373967606612,370183682380]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r111,lpe49967c818r186,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r223,lpe49967c818r166,lpe49967c818r231,lpe49967c818r230,lpe49967c818r163,lpe49967c818r16],[316,647281786228,710433282440,355072400804,479795738936,449455227168,279122228672,1192443194820,6453393105272,615210167443,214601446632,71920198540,92773147796,5080379033764,5979289488100,421164977280,9767410926956,9479999052000,6262452038252]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r223,lpe49967c818r166,lpe49967c818r230,lpe49967c818r163,lpe49967c818r21,lpe49967c818r232],[4,8193440332,8992826360,27251814044,449455227168,6073363784,3533192768,37851444348,127202973704,24855390493,2716474008,910382260,6863650316,18794141980,53646190876,373967606612,119999988000,370183682380,17426024448]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r127,lpe49967c818r198,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r223,lpe49967c818r166,lpe49967c818r230,lpe49967c818r233],[4,8193440332,8992826360,52044704584,171841905364,79271544788,6073363784,6863650316,3533192768,202787220,10396843084,72293771176,4264439545,2716474008,910382260,73703344508,87430645140,71966992708,10028576816]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r126,lpe49967c818r127,lpe49967c818r198,lpe49967c818r203,lpe49967c818r234,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r197,lpe49967c818r235],[5,10241800415,11241032950,45327062690,70898281422,99089430985,7591704730,5445632640,77949003875,4416490960,124428766268,25531774875,45570334421,297719993694,-42230577830,3395592510,1137977825,3133930255,112628073016]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r236,lpe49967c818r237,lpe49967c818r238],[10,20483600830,22482065900,3311316325976,1898034710856,198178861970,15183409460,109288306425,8832981920,1075217550410,1075217340410,2279184893340,-428320343780,6791185020,2275955650,84216864385,638064034710,42832032378,68504938966]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r107,lpe49967c818r198,lpe49967c818r203,lpe49967c818r219,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r237,lpe49967c818r223,lpe49967c818r221],[2,4096720166,4496413180,12869683772,39635772394,3036681892,21857661285,1766596384,55937211324,64403402548,4233116612,154556847600,-17159129790,1358237004,455191130,16843372877,1715912579,96119315126,47244276758]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r107,lpe49967c818r114,lpe49967c818r203,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r236,lpe49967c818r239,lpe49967c818r163,lpe49967c818r225],[2,4096720166,4496413180,13393995934,6423874262,39635772394,3036681892,21857661285,1766596384,1038033364,-13394037934,-4000,1358237004,455191130,16843372877,13394053934,3431825158,40182065804,26788091868]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r103,lpe49967c818r107,lpe49967c818r203,lpe49967c818r219,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r237,lpe49967c818r35,lpe49967c818r240,lpe49967c818r166],[6,12290160498,13489239540,120546311406,263930949098,118907317182,9110045676,15042865224,5299789152,97090892518,108818664962,271431912548,-51477389370,4074711012,1365573390,5147737737,-519205626946,45613515148,131145967710]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r241,lpe49967c818r242,lpe49967c818r163,lpe49967c818r137],[12,24580320996,26978479080,1241726934697,237814634364,18220091352,131145967710,10599578304,211773419702,617728624440,542863825096,-102954778740,8149422024,2731146780,101060237262,266862904209,10295475474,832772377689,85363120074]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r241,lpe49967c818r163,lpe49967c818r243,lpe49967c818r236,lpe49967c818r244],[6,12290160498,13489239540,462033402572,118907317182,9110045676,65572983855,5299789152,97090892518,271431912548,-51477389370,4074711012,1365573390,50530118631,186374807030,257556124068,68504938966,108818664962,5147737737]⟩]
private theorem lpe49967c818k12:FQ.allOk 18 lpe49967c818c12=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c13:List FQ.C:=[⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r203,lpe49967c818r234,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r163,lpe49967c818r245,lpe49967c818r246,lpe49967c818r16,lpe49967c818r1],[2,4096720166,4496413180,58976245782,3036681892,21857661285,1766596384,-15392529406,24921180590,94649706052,-18723780491,1358237004,455191130,16843372877,94318245580,1715912579,6258602804,39635772394,68037722108]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r114,lpe49967c818r203,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r163,lpe49967c818r245,lpe49967c818r247,lpe49967c818r248,lpe49967c818r249],[4,8193440332,8992826360,1622072250944,79271544788,6073363784,43715322570,3533192768,348718201576,-200109143292,151848453853,2716474008,910382260,33686745754,527284660120,20364233606,727138699100,1421963191652,33864816896]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r163,lpe49967c818r245,lpe49967c818r248,lpe49967c818r250],[8,16386880664,17985652720,435274427848,67729633792,158543089576,12146727568,87430645140,7066385536,-11727756444,79544657128,37250190691,5432948016,1820764520,67373491508,377272982320,6863650316,423546839404,49842361180]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r114,lpe49967c818r203,lpe49967c818r234,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r163,lpe49967c818r248,lpe49967c818r251,lpe49967c818r252],[20,40967201660,44964131800,320364103596,396357723940,30366818920,218576612850,17665963840,22135471344,-221274882616,40728467212,4408136639,13582370040,4551911300,168433728770,599999940000,17632706556,34318251580,238940846456]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r171,lpe49967c818r111,lpe49967c818r186,lpe49967c818r131,lpe49967c818r127,lpe49967c818r203,lpe49967c818r234,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r241,lpe49967c818r163,lpe49967c818r253,lpe49967c818r16],[10,20483600830,22482065900,509318069778,15183409460,17159125790,109288306425,8832981920,25992107710,35983496354,324668413356,-34318271580,6791185020,2275955650,84216864385,205925175630,505925145630,220241857624,198178861970]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r220,lpe49967c818r112,lpe49967c818r184,lpe49967c818r132,lpe49967c818r254,lpe49967c818r255],[6,12290160498,13489239540,592446137994,247204254184,118907317182,9110045676,65572983855,5299789152,525241865810,205777945286,645919789410,545977925188,-102954766740,4074711012,1365573390,50530118631,28191212970,10295475474]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r204,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r156,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r256,lpe49967c818r184,lpe49967c818r257],[54,110611444482,36672399108,121403155860,372202032451,2607714843469,3859348220379,51347281523,1070165854638,81990411084,85137846654,368366461090,47698102368,589969760489,1472940548568,1281253202788,245490127428,12290160510,7521432612]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r107,lpe49967c818r203,lpe49967c818r219,lpe49967c818r191,lpe49967c818r256,lpe49967c818r184,lpe49967c818r132,lpe49967c818r236,lpe49967c818r237],[6,12290160498,4074711012,13489239540,29319281110,427978596650,309544464246,118907317182,9110045676,65572983855,5299789152,97090892518,63205149814,271431912548,51477389370,1365573390,50530118631,45613515148,5147737737]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r203,lpe49967c818r234,lpe49967c818r191,lpe49967c818r256,lpe49967c818r184,lpe49967c818r132,lpe49967c818r241,lpe49967c818r242],[198,405575296434,134465463396,445144904820,16360126743172,3923941467006,300631507308,9387904206,2163908467215,174893042016,9527885414686,-1467532985958,2298214602702,8807046646788,1670590136592,45063921870,1667493914823,284258144326,165181393218]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r256,lpe49967c818r184,lpe49967c818r132,lpe49967c818r254,lpe49967c818r255],[6,12290160498,4074711012,13489239540,592446137994,247204254184,118907317182,9110045676,65572983855,5299789152,525241865810,205777945286,645919789410,545977925188,102954766740,1365573390,50530118631,28191212970,10295475474]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r256,lpe49967c818r184,lpe49967c818r132,lpe49967c818r254,lpe49967c818r255],[6,12290160498,4074711012,13489239540,247204254184,592446137994,118907317182,9110045676,65572983855,5299789152,772446119994,205777945286,645919789410,545977925188,102954766740,1365573390,50530118631,28191212970,10295475474]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r204,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r191,lpe49967c818r184,lpe49967c818r258],[6,12290160498,4074711012,13489239540,55841503451,274981800073,421295036319,16290973475,118907317182,9110045676,10295475474,15042865224,33686745754,5299789152,54409332481,123545753688,106704304964,1365573390,20590962948]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r106,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r107,lpe49967c818r203,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r262],[10,6791185020,22482065900,200910519010,21456844426,157996700168,40182161802,15183409460,17159125790,211930404834,25071442040,18724917386,120546405406,8832981920,-120546405406,-132826199122,-20483600830,2275955650,20091060901]⟩,⟨[lpe49967c818r175,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r106,lpe49967c818r155,lpe49967c818r156,lpe49967c818r107,lpe49967c818r203,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r263,lpe49967c818r112],[10,22482065900,200910519010,21456844426,157996700168,40182161802,15183409460,17159125790,25071442040,161787520754,18724917386,120546405406,8832981920,-120546405406,-132826199122,-20483600830,2275955650,20091060901,6791185020]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r156,lpe49967c818r107,lpe49967c818r264,lpe49967c818r218,lpe49967c818r203,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r265,lpe49967c818r257],[54,36672399108,121403155860,372202032451,2607714843469,3859348220379,1070165854638,81990411084,85137846654,368366461090,99045383891,51347281523,589969760489,1472940548568,1170641758306,-110611444482,12290160510,245490127428,7521432612]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r107,lpe49967c818r203,lpe49967c818r219,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r265,lpe49967c818r132,lpe49967c818r236,lpe49967c818r237],[6,4074711012,13489239540,29319281110,427978596650,309544464246,118907317182,9110045676,65572983855,5299789152,97090892518,63205149814,259141752050,-12290160498,1365573390,51477389370,50530118631,45613515148,5147737737]⟩]
private theorem lpe49967c818k13:FQ.allOk 18 lpe49967c818c13=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c14:List FQ.C:=[⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r131,lpe49967c818r127,lpe49967c818r203,lpe49967c818r234,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r265,lpe49967c818r132,lpe49967c818r241,lpe49967c818r242],[198,134465463396,445144904820,6832241328486,9527885414686,3923941467006,300631507308,9387904206,2163908467215,174893042016,-1467532985958,2298214602702,8401471350354,-405575296434,45063921870,1670590136592,1667493914823,284258144326,165181393218]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r71,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r265,lpe49967c818r132,lpe49967c818r254,lpe49967c818r255],[6,4074711012,13489239540,592446137994,247204254184,118907317182,9110045676,65572983855,5299789152,525241865810,205777945286,645919789410,533687764690,-12290160498,1365573390,102954766740,50530118631,28191212970,10295475474]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r100,lpe49967c818r111,lpe49967c818r131,lpe49967c818r127,lpe49967c818r198,lpe49967c818r218,lpe49967c818r203,lpe49967c818r259,lpe49967c818r260,lpe49967c818r261,lpe49967c818r265,lpe49967c818r132,lpe49967c818r254,lpe49967c818r255],[6,4074711012,13489239540,247204254184,592446137994,118907317182,9110045676,65572983855,5299789152,772446119994,205777945286,645919789410,533687764690,-12290160498,1365573390,102954766740,50530118631,28191212970,10295475474]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r106,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r107,lpe49967c818r203,lpe49967c818r266,lpe49967c818r267,lpe49967c818r261,lpe49967c818r268],[30,20373555060,67446197700,602731557030,64370533278,473990100504,120546485406,45550228380,51477377370,635791214502,75214326120,56174752158,361639216218,26498945760,-361639216218,-377994996536,20483600830,6827866950,60273182703]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r201,lpe49967c818r203,lpe49967c818r219,lpe49967c818r266,lpe49967c818r267,lpe49967c818r261,lpe49967c818r269,lpe49967c818r112,lpe49967c818r211],[42,781091842812,125462994102,706886546214,63770319732,72068328318,99567533019,5732523549,302185575624,37098524064,62732337030,-364917912654,176721237564,-246439015048,28677041162,9559013730,31366084515,28522977084,94424676780]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r71,lpe49967c818r129,lpe49967c818r204,lpe49967c818r100,lpe49967c818r111,lpe49967c818r186,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r218,lpe49967c818r203,lpe49967c818r266,lpe49967c818r267,lpe49967c818r261,lpe49967c818r270],[6,4074711012,13489239540,55841503451,274981800073,421295036319,16290973475,118907317182,9110045676,10295475474,15042865224,33686745754,5299789152,54409332481,123545753688,98510864632,4096720166,1365573390,20590962948]⟩,⟨[lpe49967c818r175,lpe49967c818r160,lpe49967c818r176,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r156,lpe49967c818r107,lpe49967c818r218,lpe49967c818r201,lpe49967c818r203,lpe49967c818r219,lpe49967c818r271,lpe49967c818r272,lpe49967c818r261],[42,28522977084,94424676780,822913288832,125462994102,832350884274,63770319732,72068328318,99567533019,5732523549,302185575624,37098524064,20910723010,168000,-239453574594,239453406594,21799148644,86031123486,9559013730]⟩]
private theorem lpe49967c818k14:FQ.allOk 18 lpe49967c818c14=true:=by decide +kernel
@[reducible] private noncomputable def lpe49967c818c15:List FQ.C:=[⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r106,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r199,lpe49967c818r112,lpe49967c818r211,lpe49967c818r273,lpe49967c818r214,lpe49967c818r274],[20,40967201660,401821038020,37449834772,396356923960,799980,30366818920,34318251580,50142884080,286125206736,241092810812,17665963840,224685196584,1439960,80363523624,13582370040,44964131800,60273202703,4551911300,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r155,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r112,lpe49967c818r211,lpe49967c818r273,lpe49967c818r214,lpe49967c818r275],[6,12290160498,120546311406,59453736588,118907301182,16000,9110045676,10295475474,9742972075,5299893149,120546181412,5299789152,163842683300,-16000,4074711012,13489239540,60273202703,1365573390,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r106,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r199,lpe49967c818r276,lpe49967c818r277,lpe49967c818r113,lpe49967c818r206,lpe49967c818r274],[20,40967201660,401821038020,37449834772,396356923960,799980,30366818920,34318251580,50142884080,286125206736,241092810812,17665963840,224685196584,1439960,80363523624,60273202703,13582370040,44964131800,4551911300,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r155,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r276,lpe49967c818r277,lpe49967c818r113,lpe49967c818r206,lpe49967c818r275],[6,12290160498,120546311406,59453736588,118907301182,16000,9110045676,10295475474,9742972075,5299893149,120546181412,5299789152,163842683300,-16000,60273202703,4074711012,13489239540,1365573390,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r106,lpe49967c818r156,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r199,lpe49967c818r278,lpe49967c818r277,lpe49967c818r279,lpe49967c818r280,lpe49967c818r274],[20,40967201660,401821038020,37449834772,396356923960,799980,30366818920,34318251580,50142884080,286125206736,241092810812,17665963840,224685196584,1439960,80363523624,60273202703,13582370040,44964131800,4551911300,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r99,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r155,lpe49967c818r107,lpe49967c818r114,lpe49967c818r190,lpe49967c818r278,lpe49967c818r277,lpe49967c818r279,lpe49967c818r280,lpe49967c818r275],[6,12290160498,120546311406,59453736588,118907301182,16000,9110045676,10295475474,9742972075,5299893149,120546181412,5299789152,163842683300,-16000,60273202703,4074711012,13489239540,1365573390,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r106,lpe49967c818r156,lpe49967c818r107,lpe49967c818r178,lpe49967c818r190,lpe49967c818r199,lpe49967c818r211,lpe49967c818r281,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r274],[20,401821038020,37449834772,396356923960,799980,30366818920,34318251580,50142884080,286125206736,241092810812,17665963840,40967201660,1439960,80363523624,7377121737,13582370040,37587010063,265652398244,4551911300,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r131,lpe49967c818r155,lpe49967c818r107,lpe49967c818r178,lpe49967c818r190,lpe49967c818r281,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r275,lpe49967c818r285],[6,120546311406,59453736588,118907301182,16000,9110045676,10295475474,9742972075,5299893149,120546181412,5299789152,12290160498,-16000,4074711012,13489239540,16220422314,1365573390,60273202703,39978105371]⟩,⟨[lpe49967c818r175,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r104,lpe49967c818r105,lpe49967c818r131,lpe49967c818r189,lpe49967c818r107,lpe49967c818r190,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r260,lpe49967c818r163,lpe49967c818r132],[3,59453650591,8000,4555022838,5147737737,23500,29726868294,17513348223,30546287409,2649918076,-8000,6744619770,8110211157,682786695,2037355506,8110193160,-6145080249,89999959000,9991915611]⟩,⟨[lpe49967c818r175,lpe49967c818r134,lpe49967c818r195,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r105,lpe49967c818r189,lpe49967c818r107,lpe49967c818r190,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r260,lpe49967c818r163,lpe49967c818r170,lpe49967c818r166],[3,43000,4000,59453658591,4555022838,5147737737,29726829294,30546326409,2649894576,-8000,6744619770,8110211157,682786695,2037355506,8110193160,-6145080249,89999991000,7521432612,35026657446]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r129,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r157,lpe49967c818r196,lpe49967c818r127,lpe49967c818r190,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r260,lpe49967c818r163,lpe49967c818r197,lpe49967c818r172,lpe49967c818r87],[1,16957121646,4894667690,19817886197,1518340946,1089126528,37607171060,7555343881,883298192,12535721020,2248206590,2703403719,227595565,679118502,2703397720,-2048360083,25105329310,626786051,37128058047,4017228447]⟩,⟨[lpe49967c818r175,lpe49967c818r8,lpe49967c818r100,lpe49967c818r111,lpe49967c818r102,lpe49967c818r103,lpe49967c818r107,lpe49967c818r198,lpe49967c818r190,lpe49967c818r199,lpe49967c818r282,lpe49967c818r283,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r260,lpe49967c818r35,lpe49967c818r166,lpe49967c818r200],[3,30546373409,59453658591,4555022838,5147737737,7521432612,2649894576,47000,-24000,8000,6744619770,8110211157,682786695,2037355506,8110193160,-6145080249,89999912000,65572983855,60273202703]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r189,lpe49967c818r127,lpe49967c818r190,lpe49967c818r288,lpe49967c818r282,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r266,lpe49967c818r267],[3,35014230408,5287409114,59453650591,8000,4555022838,5147737737,7521432612,17321509608,2649894576,25258925295,2649894576,-8000,35014277408,6744619770,682786695,2037355506,8110193160,-6061851074,2048360083]⟩,⟨[lpe49967c818r175,lpe49967c818r171,lpe49967c818r8,lpe49967c818r100,lpe49967c818r182,lpe49967c818r111,lpe49967c818r102,lpe49967c818r131,lpe49967c818r155,lpe49967c818r156,lpe49967c818r189,lpe49967c818r127,lpe49967c818r190,lpe49967c818r288,lpe49967c818r282,lpe49967c818r284,lpe49967c818r286,lpe49967c818r287,lpe49967c818r271,lpe49967c818r272],[3,35014230408,5287409114,59453650591,8000,4555022838,5147737737,7521432612,17321509608,2649894576,25258925295,2649894576,-8000,35014277408,6744619770,682786695,2037355506,8110193160,1965130908,6145080249]⟩]
private theorem lpe49967c818k15:FQ.allOk 19 lpe49967c818c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofA6463x175:Rules53 .a 256 ⟨30000003000,10182116803,-29999997000,8000,20091064901,-20091056901,0,883298192,2048360083,5000,1715912579,740547820,-12875021252,1518340946,679118502,2248206590,227595565⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit re un yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 h.oddLimit re un yn ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpe49967c818k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe49967c818k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor un yn ez ezr az hz.hw z0x0 z0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe49967c818k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz um ay ez ezr az hz.hw z0x0 z0x1 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ay ez ezr z0x0 z0x1 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpe49967c818k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpe49967c818k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un yn ezr erz z0x0 z0x1 d1x2 d1x3 d2x0
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·exact False.elim (FQ.f8 lpe49967c818k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit hz.hw z0x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut ay ez erz az z0x0 z0x1 d1x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ay ez erz z0x0 z0x1 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.floor ut ay ez erz az z0x0 z0x1 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay ez ezr z0x0 z0x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay erz az z0x0 z0x1 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ay erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ay hz.hw z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ay ez ezr z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ez erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ay ez ezr z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ay ez ezr z0x0 z0x1 d0x0 d1x0 d1x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpe49967c818k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe49967c818k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor un yn ez ezr az hz.hw z0x0 z0x1 z0x2 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut ay ez ezr az hz.hw z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor yn ay rb ez ezr az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut uv av uk ay ez kwz z0x0 z0x1 z0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpe49967c818k5 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.pay.pos ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos h.pay.pole.1 yn z0x0 z0x1 z0x2 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpe49967c818k4 0 h.q.he.2 h.q.hv.1 z0x0 d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos ut yn kwz z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lpe49967c818k4 1 z0x0 d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 yn z0x0 z0x1 z0x2 d1x0 d3x0 d3x5 d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpe49967c818k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpe49967c818k5 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.pay.pos yn z0x0 z0x1 z0x2 d0x0 d0x1 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpe49967c818k5 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos uk ay z0x0 z0x1 z0x2 d0x1 d1x1 d2x0 d2x2 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpe49967c818k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos um ut uv av uk ay ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 uv yn cm gr her z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv yn cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 uv yn cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av ay cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv yn hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 4 ζ h.q.hc h.bi h.so h.cz h.pay.pos h.oddLimit re ut ue yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 5 ζ h.q.hc h.q.hr h.q.hs h.bi h.cz h.pay.pos re ue yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur ay hk g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d2x2
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lpe49967c818k1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn ie hk hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av yn cm hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 7 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv yn cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpe49967c818k0 2 g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 8 ζ h.bi h.so h.cz h.pay.pos h.oddLimit re ut ue yn hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 9 ζ h.q.hr h.q.hs h.bi h.cz h.pay.pos re ue yn hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 10 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur ay hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x1 d5x0 d5x2
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpe49967c818k1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 11 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn ie hk hs xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv av ue ay hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpe49967c818k15 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv av ue ay hk rv xmu y d1x0 d1x1 d2x0 d2x1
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
   ·exact False.elim (FQ.f8 lpe49967c818k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpe49967c818k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut av yn hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (230) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos ut av yn hg la high.eq wax0 wax1 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn ay high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f9 lpe49967c818k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
     ·exact False.elim (FQ.f6 lpe49967c818k5 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un uv ay ie high.eq g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos un ut uv av yn hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (179) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.bi h.cz h.pay.pos ut av yn hg la high.eq wax0 wax1 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut av ay high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0
     ·exact False.elim (FQ.f5 lpe49967c818k4 2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 uv yn ay high.eq g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpe49967c818k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lpe49967c818k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 T (355) with d4x0|d4x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 p (271) with d6x0|d6x0
          ·rcases step53 k (212) with d7x0|d7x0
           ·exact False.elim (FQ.f8 lpe49967c818k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0)
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·rcases step53 a (0) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (87) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 0 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor yn lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d3x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor yn ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d8x0 d9x0
            ·rcases step53 e (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 2 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor yn ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d8x0 d9x0
             ·rcases step53 p (283) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·exact False.elim (FQ.f10 lpe49967c818k8 0 un lm high.eq g0x0 wax0 d1x1 d2x0 d7x0 d9x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 3 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ay lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d5x0 d7x0 d9x0 d11x0
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpe49967c818k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·rcases step53 b (0) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 4 ζ h.q.hc h.q.hX h.cz h.pay.floor yn lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d5x0 d7x0 d8x0 d9x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ay high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0 d7x0 d11x0 d12x0
           ·exact False.elim (FQ.f2 lpe49967c818k1 1 un d4x0 d7x0)
         ·exact False.elim (FQ.f1 lpe49967c818k0 0 d0x0 d5x4)
        ·rcases step53 k (212) with d5x0|d5x0
         ·exact False.elim (FQ.f8 lpe49967c818k6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases step53 b (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 6 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
           ·rcases step53 T (359) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (89) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 7 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ay high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0 d6x0 d7x0 d9x0
             ·exact False.elim (FQ.f2 lpe49967c818k1 2 un d8x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ay ie high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d5x0 d8x0
          ·exact False.elim (FQ.f1 lpe49967c818k0 3 d4x0 d6x4)
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpe49967c818k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ay ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lpe49967c818k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 p (798) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 11 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ut yn ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz ut yn hg high.eq wax0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpe49967c818k0 1 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k12 15 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases splitGap53 h.q.hp (by decide) (104) with d3x0|d3x0
       ·rcases step53 k (220) with d4x0|d4x0
        ·rcases step53 b (0) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 0 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d4x0 d5x0 d6x0
          ·exact False.elim (FQ.f3 lpe49967c818k2 1 h.q.he.2 d0x1 d1x0 d6x0)
         ·exact False.elim (FQ.f4 lpe49967c818k3 0 h.q.he.2 h.bi d0x1 d1x0 d5x0)
        ·rcases step53 p (324) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 1 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ay hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 a (68) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 3 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ay hg high.eq high.w5 wax0 wax1 wax2 d0x0 d1x0 d4x0 d5x0 d6x0
       ·rcases step53 b (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 4 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d3x0 d4x0
        ·exact False.elim (FQ.f4 lpe49967c818k3 0 h.q.he.2 h.bi d0x1 d1x0 d4x0)
     ·exact False.elim (FQ.f6 lpe49967c818k5 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.floor av yn lm high.eq g0x0 wax0 wax1 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut ay ie high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.floor ut av yn lm high.eq g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos un ut uv av yn high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv av yn high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av yn ya lm high.eq g0x0 g0x1 y d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k13 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor ut ay high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ay ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos un ut uv av yn high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 4 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut av yn la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.floor ut av yn lm high.eq g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 lpe49967c818k14 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut av yn lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofA6463x175
