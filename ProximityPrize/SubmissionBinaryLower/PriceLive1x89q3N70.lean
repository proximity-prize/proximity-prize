import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1612758065 (.sub (.v 0) (.v 1))) (.mul 1132327567 (.v 1))) (.mul (-1587228403) (.v 2))) (.mul 374834672 (.v 3))) (.mul 919831687 (.sub (.v 4) (.v 5)))) (.mul 1294650360 (.v 6))) (.mul (-285366441) (.sub (.v 7) (.v 5)))) (.mul 89087572 (.v 8))) (.mul 28983862 (.v 9))) (.mul 41669583 (.v 10))) (.mul 100 (.v 11))) (.mul 60867585 (.v 12))) (.mul 17707771 (.v 13))) (.mul 18218297 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr9:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr16:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def _fqr17:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def _fqr18:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr19:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr20:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr23:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def _fqr24:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def _fqr25:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def _fqr26:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr27:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr29:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr30:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr32:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def _fqr33:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr34:FQ.R:=.le (.add (.sub (.v 0) (.mul 2 (.v 1))) (.k 1)) (.v 2)
private noncomputable def _fqr35:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr36:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def _fqr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr38:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr40:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr41:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr54:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr55:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr56:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def _fqr57:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.k 32)
private noncomputable def _fqr58:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 1))) (.k 1))
private noncomputable def _fqr59:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def _fqr60:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr61:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr62:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr63:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def _fqr64:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def _fqr65:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def _fqr66:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr67:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr69:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def _fqr70:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr71:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def _fqr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def _fqr73:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def _fqr74:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def _fqr75:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr76:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr77:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def _fqr78:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def _fqr80:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr81:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def _fqr82:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def _fqr83:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr84:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1612758065 (.sub (.v 0) (.v 1))) (.mul 1132327567 (.v 1))) (.mul (-1587228403) (.v 2))) (.mul 374834672 (.v 3))) (.mul 919831687 (.sub (.v 4) (.v 5)))) (.mul 1294650360 (.v 6))) (.mul (-285366441) (.sub (.v 7) (.v 5)))) (.mul 89087572 (.v 8))) (.mul 5000 (.v 6))) (.mul 28983862 (.v 9))) (.mul 41669583 (.v 10))) (.mul (-512144064) (.v 11))) (.mul 100 (.v 12))) (.mul 60867585 (.v 13))) (.mul 17707771 (.v 14))) (.mul 18218297 (.v 15))) (.k 0)
private noncomputable def _fqr85:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def _fqr86:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr87:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def _fqr88:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr89:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr90:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def _fqr91:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr92:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr94:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def _fqr95:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr96:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr97:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr98:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr99:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def _fqr100:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def _fqr101:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def _fqr102:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def _fqr103:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def _fqr104:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def _fqr105:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def _fqr106:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def _fqr107:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def _fqr108:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def _fqr109:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr110:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def _fqr111:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def _fqr112:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr113:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def _fqr114:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr115:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def _fqr116:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr117:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr118:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def _fqr119:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr120:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def _fqr121:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def _fqr122:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def _fqr123:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr124:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def _fqr125:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def _fqr126:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def _fqr127:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def _fqr128:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def _fqr129:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def _fqr130:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def _fqr131:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def _fqr132:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr133:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def _fqr134:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def _fqr135:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def _fqr136:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def _fqr137:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr138:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr139:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr140:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr141:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr142:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr143:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr144:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def _fqr145:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr146:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr147:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr148:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr149:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr150:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def _fqr151:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr152:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def _fqr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def _fqr155:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr156:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr157:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr158:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def _fqr159:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def _fqr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def _fqr161:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def _fqr162:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def _fqr163:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def _fqr164:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def _fqr165:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr166:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr167:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def _fqr168:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr169:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 3 (.k 32))
private noncomputable def _fqr171:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr172:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr173:FQ.R:=.le (.v 8) (.k 30)
private noncomputable def _fqr174:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr175:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr176:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 4)
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def _fqr178:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def _fqr179:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr180:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr181:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 4)) (.sub (.mul 2 (.v 5)) (.v 6))
private noncomputable def _fqr182:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def _fqr183:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 3)) (.v 8))
private noncomputable def _fqr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def _fqr185:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 10))
private noncomputable def _fqr186:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.v 2)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr187:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def _fqr188:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 8))
private noncomputable def _fqr189:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 5 (.k 32))
private noncomputable def _fqr190:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def _fqr191:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def _fqr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def _fqr193:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def _fqr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def _fqr195:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def _fqr196:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 1)) (.v 3)) (.v 4))
private noncomputable def _fqr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul 5 (.k 32))
private noncomputable def _fqr198:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 11))
private noncomputable def _fqr199:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def _fqr200:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 5)) (.v 2))
private noncomputable def _fqr201:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr202:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def _fqr203:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def _fqr204:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def _fqr205:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def _fqr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 5 (.k 32))
private noncomputable def _fqr207:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr208:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr209:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def _fqr210:FQ.R:=.le (.k 32) (.v 0)
private noncomputable def _fqr211:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr212:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 5 (.k 32))
private noncomputable def _fqr213:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr214:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def _fqr215:FQ.R:=.le (.v 3) (.k 24)
private noncomputable def _fqr216:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr217:FQ.R:=.le (.add (.k 24) (.k 1)) (.v 4)
private noncomputable def _fqr218:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr220:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def _fqr222:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def _fqr223:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def _fqr224:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 6))
private noncomputable def _fqr225:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def _fqr226:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul 6 (.k 32))
private noncomputable def _fqr227:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 0))) (.mul 4 (.v 8))) (.mul 10 (.v 2))) (.mul 48 (.v 1))) (.k 28)) (.v 9)
private noncomputable def _fqr228:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 0))
private noncomputable def _fqr229:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 2))) (.mul 4 (.k 10))
private noncomputable def _fqr230:FQ.R:=.le (.v 9) (.k 18)
private noncomputable def _fqr231:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def _fqr232:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def _fqr233:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr234:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def _fqr235:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def _fqr236:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def _fqr237:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 4))) (.mul 2 (.v 3))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr238:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def _fqr239:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def _fqr240:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 7))) (.v 6)) (.v 3))) (.mul 4 (.v 9))) (.mul 10 (.v 1))) (.mul 48 (.v 2))) (.k 28)) (.v 10)
private noncomputable def _fqr241:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 1))) (.mul 4 (.k 10))
private noncomputable def _fqr242:FQ.R:=.le (.v 10) (.k 18)
private noncomputable def _fqr243:FQ.R:=.le (.v 8) (.k 26)
private noncomputable def _fqr244:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def _fqr245:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def _fqr246:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr247:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr248:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def _fqr249:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def _fqr250:FQ.R:=.le (.v 1) (.k 46)
private noncomputable def _fqr251:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr252:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def _fqr253:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 11))
private noncomputable def _fqr254:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr255:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def _fqr256:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr257:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def _fqr258:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def _fqr259:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def _fqr260:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 2))) (.mul 15 (.v 2))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 5))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.k 1)) (.v 2)) (.v 5)))) (.mul 2 (.v 8))
private noncomputable def _fqr261:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def _fqr262:FQ.R:=.le (.v 8) (.k 79)
private noncomputable def _fqr263:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def _fqr264:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr265:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def _fqr266:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr267:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr268:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr269:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr270:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr271:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr272:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr273:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def _fqr274:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr275:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def _fqr276:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def _fqr277:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def _fqr278:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr279:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def _fqr280:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def _fqr281:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr282:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1847026953 (.sub (.v 0) (.v 1))) (.mul 1829193211 (.v 1))) (.mul (-1718543233) (.v 2))) (.mul 459090392 (.v 3))) (.mul 960652764 (.sub (.v 4) (.v 5)))) (.mul (-1419727156) (.v 6))) (.mul (-320717301) (.sub (.v 7) (.v 5)))) (.mul 62477561 (.v 8))) (.mul 25829523 (.v 9))) (.mul 37135220 (.v 10))) (.mul 100 (.v 11))) (.mul 53778841 (.v 12))) (.mul 51809707 (.v 13))) (.k 0)
private noncomputable def _fqr283:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr284:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr285:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def _fqr286:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def _fqr287:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr288:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr289:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr290:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr291:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def _fqr292:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr293:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr294:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def _fqr295:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr296:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr297:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr298:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr299:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr300:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr301:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr302:FQ.R:=.le (.v 14) (.mul 2 (.v 4))
private noncomputable def _fqr303:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr304:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def _fqr305:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def _fqr306:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr307:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr308:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr309:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr310:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def _fqr311:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def _fqr312:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def _fqr313:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr314:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr315:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 32))
private noncomputable def _fqr316:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 7))
private noncomputable def _fqr317:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def _fqr318:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 3)))
private noncomputable def _fqr319:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr320:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def _fqr321:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr322:FQ.R:=.le (.mul 32 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr323:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr324:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def _fqr325:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def _fqr326:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr327:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def _fqr328:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def _fqr329:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr330:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1847026953 (.sub (.v 0) (.v 1))) (.mul 1829193211 (.v 1))) (.mul (-1718543233) (.v 2))) (.mul 459090392 (.v 3))) (.mul 960652764 (.sub (.v 4) (.v 5)))) (.mul (-1419727156) (.v 6))) (.mul (-320717301) (.sub (.v 7) (.v 5)))) (.mul 62477561 (.v 8))) (.mul 1706377263 (.v 6))) (.mul 25829523 (.v 9))) (.mul 37135220 (.v 10))) (.mul (-525967605) (.v 11))) (.mul 100 (.v 12))) (.mul 53778841 (.v 13))) (.mul 51809707 (.v 14))) (.k 0)
private noncomputable def _fqr331:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def _fqr332:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr333:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr334:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def _fqr335:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def _fqr336:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def _fqr337:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def _fqr338:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def _fqr339:FQ.R:=.le (.mul 6 (.k 32)) (.v 14)
private noncomputable def _fqr340:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def _fqr341:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 13)
private noncomputable def _fqr342:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def _fqr343:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def _fqr344:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def _fqr345:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def _fqr346:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def _fqr347:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr348:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 8))
private noncomputable def _fqr349:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def _fqr350:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 14))
private noncomputable def _fqr351:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def _fqr352:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def _fqr353:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def _fqr354:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def _fqr355:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def _fqr356:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def _fqr357:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 5)) (.mul 2 (.v 4)))
private noncomputable def _fqr358:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul 2 (.k 10))
private noncomputable def _fqr359:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 4))
private noncomputable def _fqr360:FQ.R:=.eq (.v 2) (.k 32)
private noncomputable def _fqr361:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def _fqr362:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul 3 (.v 6)) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def _fqr363:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def _fqr364:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def _fqr365:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def _fqr366:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def _fqr367:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr368:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def _fqr369:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr370:FQ.R:=.le (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def _fqr371:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def _fqr372:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr373:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr18,_fqr19],[1,1]⟩,⟨[_fqr19,_fqr18],[1,1]⟩,⟨[_fqr100,_fqr101],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr231,_fqr232,_fqr233],[1,1,1]⟩,⟨[_fqr3,_fqr250,_fqr251],[2,1,1]⟩,⟨[_fqr19,_fqr252,_fqr253],[2,1,1]⟩,⟨[_fqr19,_fqr319,_fqr320],[2,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr34,_fqr35],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr210,_fqr211,_fqr212,_fqr213,_fqr214,_fqr215],[8,(-4),1,4,4,8]⟩]
private theorem _fqk3:FQ.allOk 5 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr179,_fqr195,_fqr196,_fqr197,_fqr198,_fqr199,_fqr200],[10,12,(-6),1,10,(-6),2]⟩,⟨[_fqr179,_fqr155,_fqr268,_fqr269,_fqr270,_fqr264],[2,1,1,1,(-3),1]⟩,⟨[_fqr3,_fqr313,_fqr314,_fqr315,_fqr316],[4,4,4,1,4]⟩,⟨[_fqr179,_fqr155,_fqr355,_fqr356,_fqr62,_fqr357,_fqr358],[19,6,8,2,3,3,12]⟩,⟨[_fqr179,_fqr155,_fqr268,_fqr270,_fqr264,_fqr269],[2,1,1,(-3),1,1]⟩,⟨[_fqr259,_fqr370,_fqr263,_fqr264,_fqr371],[1,1,(-5),1,1]⟩]
private theorem _fqk4:FQ.allOk 6 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr3,_fqr56,_fqr57,_fqr58,_fqr59,_fqr60,_fqr61,_fqr62],[2,62,(-4),2,1,(-62),17,22]⟩,⟨[_fqr3,_fqr359,_fqr360,_fqr62,_fqr361,_fqr362,_fqr247,_fqr363],[8,3,6,4,1,3,9,6]⟩]
private theorem _fqk5:FQ.allOk 7 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr3,_fqr147,_fqr21,_fqr148,_fqr149,_fqr150,_fqr151,_fqr152,_fqr153],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr3,_fqr147,_fqr21,_fqr148,_fqr149,_fqr150,_fqr151,_fqr152,_fqr154],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr3,_fqr147,_fqr21,_fqr148,_fqr149,_fqr150,_fqr152,_fqr160,_fqr161],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem _fqk6:FQ.allOk 8 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr3,_fqr155,_fqr166,_fqr167,_fqr168,_fqr169,_fqr170,_fqr171,_fqr172,_fqr173],[14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[_fqr179,_fqr155,_fqr180,_fqr148,_fqr4,_fqr181,_fqr182,_fqr183,_fqr184,_fqr185],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr3,_fqr155,_fqr21,_fqr186,_fqr150,_fqr187,_fqr188,_fqr189,_fqr190,_fqr191],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[_fqr3,_fqr155,_fqr166,_fqr167,_fqr168,_fqr169,_fqr206,_fqr172,_fqr203,_fqr207],[56,8,8,8,24,(-4),(-1),4,20,24]⟩,⟨[_fqr258,_fqr259,_fqr224,_fqr225,_fqr226,_fqr260,_fqr261,_fqr262,_fqr263,_fqr264],[2,40,40,80,(-10),1,40,2,(-42),30]⟩,⟨[_fqr179,_fqr155,_fqr180,_fqr148,_fqr347,_fqr150,_fqr348,_fqr349,_fqr350,_fqr172],[10,14,6,2,2,12,(-6),1,10,6]⟩]
private theorem _fqk7:FQ.allOk 9 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr3,_fqr155,_fqr21,_fqr224,_fqr225,_fqr226,_fqr227,_fqr228,_fqr229,_fqr230,_fqr92],[105,48,2,60,120,(-10),1,100,4,1,55]⟩]
private theorem _fqk8:FQ.allOk 10 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr3,_fqr155,_fqr234,_fqr235,_fqr236,_fqr237,_fqr238,_fqr239,_fqr240,_fqr241,_fqr242,_fqr243],[292,16,292,92,316,80,584,(-139),8,32,8,236]⟩]
private theorem _fqk9:FQ.allOk 11 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr282,_fqr1,_fqr3,_fqr21,_fqr283,_fqr5,_fqr6,_fqr7,_fqr8,_fqr45,_fqr10,_fqr11,_fqr284,_fqr13,_fqr14],[1,62477561,1049385518,1120911079,3200,17833742,100,25829523,37135220,639941863,639938663,779788493,(-459077592),53778841,51809707]⟩,⟨[_fqr282,_fqr1,_fqr3,_fqr21,_fqr283,_fqr5,_fqr7,_fqr8,_fqr45,_fqr10,_fqr11,_fqr284,_fqr13,_fqr16,_fqr285],[1,62477561,1049385518,1120911079,3200,17833742,25829523,37135220,639941863,639938663,779788493,(-459077592),53778841,100,51809707]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr75,_fqr10,_fqr11,_fqr76,_fqr32,_fqr311],[2,124955122,107557682,3845282752,1603460594,32000,35667484,200,496595549,17219682,246658006,2592796306,401742016,835597477,103619414]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr5,_fqr6,_fqr7,_fqr31,_fqr9,_fqr290,_fqr78,_fqr12,_fqr79,_fqr312],[1,62477561,53778841,129469263,1699707948,17833742,100,25829523,37135220,565665023,1290257893,214142670,639935463,240163191,51809707]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr5,_fqr7,_fqr31,_fqr9,_fqr290,_fqr78,_fqr12,_fqr79,_fqr16,_fqr285],[1,62477561,53778841,129469263,1699707948,17833742,25829523,37135220,565665023,1290257893,214142670,639935463,240163191,100,51809707]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr86,_fqr5,_fqr6,_fqr7,_fqr8,_fqr12,_fqr317,_fqr55,_fqr62,_fqr318],[1,62477561,53778841,1419727156,409450055,779807693,17833742,100,25829523,37135220,639935463,51809707,1718543233,639935463,188353484]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr155,_fqr29,_fqr6,_fqr7,_fqr317,_fqr321,_fqr55,_fqr62,_fqr322,_fqr323],[6,374865366,322673046,3119134772,6403315560,1452612934,1559615386,600,154977138,310858242,5399228164,4072797854,3393990138,219686137,222811320]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr12,_fqr317,_fqr321,_fqr55,_fqr62,_fqr322,_fqr70],[1,62477561,53778841,1829177211,17833742,100,25829523,37135220,16000,51809707,1419727156,1718543233,639935463,166578305,779807693]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr21,_fqr155,_fqr29,_fqr6,_fqr7,_fqr8,_fqr290,_fqr82,_fqr317,_fqr62,_fqr326],[1,62477561,53778841,1137139375,1403530860,692037836,709871578,100,25829523,37135220,282587781,188353484,51809707,639935463,1349807041]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr78,_fqr82,_fqr317,_fqr321,_fqr60,_fqr62,_fqr329],[4,249910244,215115364,4197542072,71334968,400,103318092,148540880,3119230772,113478473,207238828,2559741852,635711388,2559741852,3119166772]⟩]
private theorem _fqk10:FQ.allOk 14 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[6,534525432,12529587369,1319028830,757304913,2882582988,600,173903172,250017498,735278138,1535756669,3225928540,1513729894,365205510,106246626,109309782]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[6,534525432,12529587369,1319028830,757304913,2882582988,173903172,250017498,735278138,1535756669,3225928540,1513729894,365205510,106246626,600,109309782]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr75,_fqr11,_fqr76,_fqr77,_fqr32,_fqr74],[3,267262716,182602755,7603586139,7492735877,4815150968,164364018,1441291494,300,1125601041,28983862,3719635059,570964624,53123313,1696204980,54654891]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr6,_fqr7,_fqr31,_fqr67,_fqr9,_fqr78,_fqr12,_fqr79,_fqr80,_fqr81],[4,356350288,243470340,5178601440,649355168,1921721992,400,115935448,166678332,1608986060,595518260,2045286192,2537860984,707338435,70831084,72873188]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr7,_fqr31,_fqr67,_fqr9,_fqr78,_fqr12,_fqr79,_fqr80,_fqr16,_fqr17],[4,356350288,243470340,5178601440,649355168,1921721992,115935448,166678332,1608986060,595518260,2045286192,2537860984,707338435,70831084,400,72873188]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr6,_fqr7,_fqr31,_fqr67,_fqr9,_fqr78,_fqr12,_fqr80,_fqr82,_fqr83],[4,356350288,243470340,5178601440,649355168,1921721992,400,115935448,166678332,1608986060,595518260,2045286192,2537860984,70831084,634465247,72873188]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr15,_fqr5,_fqr6,_fqr7,_fqr10,_fqr11,_fqr23,_fqr286,_fqr287,_fqr288],[86,5373070246,4624980326,44776061199,174214483460,8037277595,5867995866,1533701812,8600,1422931748,23525188759,137479411990,(-21606435160),4455634802,1875959716,798407230]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr28,_fqr29,_fqr6,_fqr289,_fqr7,_fqr31,_fqr290,_fqr23,_fqr286,_fqr287,_fqr32,_fqr291],[4,249910244,215115364,44394903120,46620365966,71334968,400,17376148378,103318092,1279870926,4363370214,(-7727421425),207238828,1315538410,1131330046,18691686788]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr292],[6,374865366,322673046,1419210917,7205081898,705920678,107002452,600,757811020,1919806389,9533056338,(-1497670618),310858242,17074670,1696995069,77488569]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr5,_fqr6,_fqr289,_fqr8,_fqr45,_fqr290,_fqr10,_fqr11,_fqr23,_fqr286,_fqr287,_fqr293],[106,6622621466,5700557146,94881572564,1890376652,10600,39925894885,3936333320,63260972338,7959261250,65547065708,68996881298,(-28141635948),5491828942,1143046685,1368964719]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr10,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr294,_fqr295],[6,374865366,322673046,5916431444,162305365,107002452,600,997285566,922520823,7191324598,(-1497670618),310858242,17074670,774474246,1170865870,77488569]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr296],[6,374865366,322673046,4906196522,7205081898,705920678,107002452,600,757811020,1919806389,9533056338,(-1497670618),310858242,17074670,1696995069,77488569]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr297],[6,374865366,322673046,256882382,2555767758,2255692058,107002452,600,757811020,1919806389,6433513578,(-1497670618),310858242,17074670,1696995069,77488569]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr298,_fqr299],[922,57604311242,49584091402,223126337814,577241109666,345063525086,16442710124,92200,295010248443,1080868985246,(-231703206126),47768549854,3404384870,260771575603,3278424436,8628985667]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr300],[12,749730732,645346092,1030355224,5111535516,4511384116,214004904,1200,999031580,3839612778,12867027156,(-2995341236),621716484,34149340,3393990138,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr301],[24,1499461464,1290692184,4127072288,14355794712,9022768232,428009808,2400,964882240,7679225556,27800416152,(-5990682472),1243432968,68298680,6787980276,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr28,_fqr5,_fqr6,_fqr31,_fqr290,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr294,_fqr298,_fqr302],[158,9871454638,8497056878,18824483405,2817731236,15800,50554901577,154401543317,49151902046,(-59660961054),8185933706,10560783700,44687536817,39177589414,2040532317,231036980488]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr303,_fqr299],[30,1874326830,1613365230,7553427495,20356948990,11278460290,535012260,3000,9599031945,35956622990,(-7488353090),1554291210,85373350,8484975345,117086587,270356258]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr28,_fqr5,_fqr6,_fqr31,_fqr290,_fqr11,_fqr23,_fqr286,_fqr287,_fqr32,_fqr294,_fqr303,_fqr302],[158,9871454638,8497056878,1260407765,2817731236,15800,50554901577,139937010437,65166206306,(-56561418294),8185933706,9011012320,44687536817,42277132174,2040532317,218380514218]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr15,_fqr5,_fqr6,_fqr304,_fqr10,_fqr11,_fqr23,_fqr286,_fqr288],[2,124955122,107557682,904341805,453027968,3798646796,229055569,125929486,35667484,200,33091436,547097413,3070769218,(-481404168),103619414,18567610]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr15,_fqr5,_fqr6,_fqr305,_fqr10,_fqr11,_fqr23,_fqr286,_fqr306,_fqr288],[3,187432683,161336523,1336090265,282444720,5891349844,87035438,53501226,300,300407407,370035009,5003251059,(-788289124),155429121,16545718,27851415]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr5,_fqr6,_fqr289,_fqr8,_fqr45,_fqr290,_fqr10,_fqr23,_fqr286,_fqr306,_fqr291],[4,249910244,215115364,159099804,3265960908,71334968,400,4669002152,148540880,493380012,3821051068,1526560932,(-2099882185),207238828,34439364,5185592612]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr292],[2,124955122,107557682,399080069,239045380,2265096606,246690006,35667484,200,258295230,639935463,3109386766,(-487840426),103619414,565665023,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr307,_fqr23,_fqr286,_fqr32,_fqr296],[2,124955122,107557682,428860301,239045380,246690006,35667484,200,258295230,639935463,1976838463,1132548303,(-487840426),103619414,565665023,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr297],[2,124955122,107557682,11637224,239045380,715325226,763280466,35667484,200,258295230,639935463,2076205846,(-487840426),103619414,565665023,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr293,_fqr207,_fqr299],[4,249910244,215115364,994681220,1430650452,2043151392,71334968,400,1279870926,4152411692,(-975680852),207238828,1131330046,25829523,105873167,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr307,_fqr23,_fqr286,_fqr32,_fqr207,_fqr300],[4,249910244,215115364,478090760,1526560932,71334968,400,344393640,1279870926,3437086466,715325226,(-975680852),207238828,1131330046,519853958,8609841]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr307,_fqr23,_fqr286,_fqr32,_fqr207,_fqr301],[8,499820488,430230728,956181520,3053121864,142669936,800,344393640,2559741852,6874172932,2119437732,(-1951361704),414477656,2262660092,1039707916,8609841]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr302,_fqr296],[2,124955122,107557682,1561408604,497340610,2265096606,246690006,35667484,200,639935463,3109386766,(-487840426),103619414,565665023,258295230,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr308,_fqr11,_fqr23,_fqr286,_fqr32,_fqr302,_fqr297],[2,124955122,107557682,508977834,715325226,265939856,35667484,200,391265158,497340610,2076205846,(-487840426),103619414,316994718,258295230,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr4,_fqr15,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr293,_fqr299],[250,15619390250,13444710250,57932649570,97885506610,120285840310,3176195010,4458435500,25000,79991932875,263760657430,(-60980053250),12952426750,70708127875,1561408604,1667281771]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr308,_fqr11,_fqr23,_fqr286,_fqr32,_fqr302,_fqr300],[4,249910244,215115364,1017955668,1430650452,704076532,71334968,400,868628726,822484400,4152411692,(-975680852),207238828,720087846,344393640,8609841]⟩]
private theorem _fqk11:FQ.allOk 15 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr302,_fqr301],[8,499820488,430230728,1079729816,1300575160,4238875464,3053121864,142669936,800,2559741852,8993610664,(-1951361704),414477656,2262660092,344393640,8609841]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr15,_fqr5,_fqr6,_fqr309,_fqr31,_fqr308,_fqr11,_fqr23,_fqr286,_fqr32,_fqr294,_fqr295],[2,124955122,107557682,1232043686,64000,35667484,200,136760241,520444773,238981380,2334565076,(-487840426),103619414,446174333,387410845,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr4,_fqr5,_fqr6,_fqr289,_fqr31,_fqr11,_fqr23,_fqr286,_fqr32,_fqr296],[2,124955122,107557682,1561408604,239045380,2265096606,246690006,35667484,200,258295230,639935463,3109386766,(-487840426),103619414,565665023,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr5,_fqr6,_fqr289,_fqr8,_fqr45,_fqr308,_fqr10,_fqr11,_fqr307,_fqr23,_fqr286,_fqr297],[2,124955122,107557682,213960018,35667484,200,258295230,74270440,7644626,239045380,524235086,1301288156,774917690,(-487840426),103619414,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr11,_fqr307,_fqr23,_fqr286,_fqr298,_fqr299],[22,1374506342,1183134502,3404384870,3221539648,392342324,2200,816974840,2713590066,8396085126,12118660261,12785965885,(-5366244686),1139813554,77488569,206636184]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr5,_fqr6,_fqr289,_fqr8,_fqr45,_fqr10,_fqr11,_fqr307,_fqr23,_fqr286,_fqr300],[4,249910244,215115364,478090760,1039707916,71334968,400,344393640,148540880,493380012,1526560932,2430379492,1722032200,(-975680852),207238828,8609841]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr5,_fqr6,_fqr289,_fqr8,_fqr45,_fqr10,_fqr11,_fqr307,_fqr23,_fqr286,_fqr301],[8,499820488,430230728,956181520,2079415832,142669936,800,344393640,297081760,986760024,3053121864,4860758984,4132851680,(-1951361704),414477656,8609841]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr3,_fqr21,_fqr5,_fqr6,_fqr289,_fqr31,_fqr10,_fqr11,_fqr23,_fqr286,_fqr32,_fqr296],[2,124955122,107557682,1808098610,239045380,2758476618,35667484,200,258295230,393245457,246690006,3109386766,(-487840426),103619414,318975017,25829523]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr21,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr11,_fqr307,_fqr23,_fqr286,_fqr303,_fqr299],[20,1249551220,1075576820,2390453800,3562669790,356674840,2000,742704400,2466900060,7632804660,11333962565,12011048195,(-4878404260),1036194140,77488569,180806661]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr15,_fqr5,_fqr7,_fqr8,_fqr304,_fqr45,_fqr10,_fqr11,_fqr23,_fqr16,_fqr285],[43,2686535123,2312490163,9445157662,64990720685,1049385518,766850906,61283971,1596814460,1049385518,19122140765,23319682837,46124357015,(-7033992750),4300,2227817401]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr5,_fqr6,_fqr7,_fqr31,_fqr11,_fqr310,_fqr72,_fqr311,_fqr32,_fqr287],[2,124955122,107557682,5759451167,37899307439,25418453873,35667484,200,51659046,639935463,7958970016,639935463,(-1509416122),103619414,565665023,639935463]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr21,_fqr28,_fqr4,_fqr15,_fqr5,_fqr6,_fqr309,_fqr31,_fqr11,_fqr72,_fqr311,_fqr32,_fqr306],[2,124955122,107557682,2284346456,535840310,86130410,258295230,35667484,200,160559596,639935463,2592796306,(-401742016),103619414,565665023,17219682]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr15,_fqr5,_fqr6,_fqr304,_fqr132,_fqr10,_fqr11,_fqr72,_fqr311,_fqr288],[2,124955122,107557682,451313837,2892590860,229055569,125929486,35667484,200,33091436,453027968,94069445,3070769218,(-481404168),103619414,18567610]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr15,_fqr5,_fqr6,_fqr304,_fqr132,_fqr10,_fqr11,_fqr76,_fqr288,_fqr311],[2,124955122,107557682,451313837,2892590860,229055569,125929486,35667484,200,33091436,453027968,94069445,3070769218,481404168,18567610,103619414]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr155,_fqr29,_fqr6,_fqr7,_fqr8,_fqr82,_fqr317,_fqr55,_fqr62,_fqr327,_fqr294],[6,374865366,322673046,8518362936,6403315560,1452612934,1559615386,600,154977138,222811320,2479927945,310858242,4072797854,3839612778,10798456328,5399228164]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr155,_fqr29,_fqr6,_fqr8,_fqr82,_fqr317,_fqr55,_fqr62,_fqr327,_fqr294,_fqr293],[12,749730732,645346092,16261840182,4747819944,3421816328,3635821232,1200,445622640,5089003505,621716484,6079233868,7679225556,27279407716,11315046788,154977138]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr155,_fqr29,_fqr6,_fqr8,_fqr82,_fqr317,_fqr55,_fqr62,_fqr327,_fqr294,_fqr298],[6,374865366,322673046,8130920091,1599024282,1969203394,2076205846,600,222811320,2996518405,310858242,2006436014,3839612778,14931180008,4366047244,77488569]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr155,_fqr29,_fqr6,_fqr8,_fqr82,_fqr317,_fqr55,_fqr62,_fqr327,_fqr294,_fqr303],[12,749730732,645346092,16261840182,1648277184,4454997248,4669002152,1200,445622640,6122184425,621716484,1946510188,7679225556,29345769556,9248684948,154977138]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr218,_fqr3,_fqr5,_fqr6,_fqr7,_fqr9,_fqr82,_fqr317,_fqr321,_fqr55,_fqr174,_fqr328,_fqr288],[4,249910244,215115364,3676195072,3751919432,71334968,400,66182872,5347343972,299154573,207238828,1817037452,6874172932,3158954320,185676100,37135220]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr28,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr67,_fqr9,_fqr87,_fqr16,_fqr88,_fqr83,_fqr90],[1,53778841,1377871476,777416045,95644731,113478473,100,25829523,37135220,200563189,439372274,62477561,1043337828,286650107,51809707,753413936]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr87,_fqr16,_fqr88,_fqr97,_fqr74,_fqr90],[6,322673046,1041092926,1682895112,1452612934,1559615386,600,154977138,222811320,3393990138,374865366,8017516064,678807716,91172105,310858242,5399228164]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr87,_fqr16,_fqr88,_fqr23,_fqr74,_fqr90],[6,322673046,1041092926,1682895112,1452612934,1559615386,600,154977138,222811320,3393990138,374865366,8017516064,678807716,91172105,310858242,5399228164]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr88,_fqr23,_fqr102,_fqr90,_fqr103,_fqr74],[6,322673046,1041092926,1682895112,1452612934,1559615386,600,154977138,222811320,3393990138,678807716,91172105,8017516064,5399228164,(-374865366),310858242]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr88,_fqr23,_fqr90,_fqr104,_fqr105,_fqr74],[6,322673046,1041092926,1682895112,1452612934,1559615386,600,154977138,222811320,3393990138,678807716,91172105,5399228164,(-7892560942),124955122,310858242]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr88,_fqr23,_fqr90,_fqr106,_fqr107,_fqr74],[6,322673046,1041092926,1682895112,1452612934,1559615386,600,154977138,222811320,3393990138,678807716,91172105,5399228164,7642650698,374865366,310858242]⟩,⟨[_fqr330,_fqr2,_fqr3,_fqr155,_fqr13,_fqr7,_fqr31,_fqr67,_fqr87,_fqr16,_fqr88,_fqr332,_fqr108,_fqr109,_fqr14,_fqr74],[8,868252106,11522318216,1416945450,800,206636184,297081760,4525320184,499820488,2971178738,2984564136,1559615386,6679099090,138373091,430230728,414477656]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr283,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr132,_fqr333,_fqr143,_fqr134,_fqr136,_fqr339],[30,1874326830,8599503210,22417545855,1443022848,4377018974,4912031234,3000,774885690,1114056600,9599031945,1823442100,15954086027,15779028150,1613365230,1554291210]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr88,_fqr134,_fqr162,_fqr115,_fqr165,_fqr62],[6,374865366,322673046,3046330952,10476113414,1452612934,1559615386,600,154977138,222811320,4072797854,3155805630,91172105,310858242,5399228164,3839612778]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr134,_fqr192,_fqr17,_fqr62,_fqr55,_fqr201],[6,374865366,322673046,7119128806,6403315560,1452612934,1559615386,600,154977138,222811320,3155805630,91172105,310858242,3839612778,4072797854,5399228164]⟩]
private theorem _fqk12:FQ.allOk 15 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr22,_fqr5,_fqr6,_fqr7,_fqr10,_fqr11,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27],[172,15323062384,10469224620,516356109312,293654347138,22133246841,10347431165,82634045656,17200,3193432195,45605050811,237723765416,(-36812753226),3045736612,3133547084,1388470820,1791792069]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr29,_fqr6,_fqr30,_fqr7,_fqr31,_fqr23,_fqr24,_fqr25,_fqr26,_fqr32,_fqr33],[4,356350288,243470340,7408392928,91178989044,89841014688,1921721992,400,21403344844,115935448,1268930492,(-9781840735),70831084,72873188,2229791488,1102252160,23633136332]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr36,_fqr37,_fqr38],[1,89087572,60867585,2470453720,329620387,984186528,480430498,100,317232623,1103343705,(-238627978),17707771,18218297,275563040,213186634,14491931,571292578]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr39],[1,89087572,60867585,3548963883,1753659501,571292578,54788006,480430498,100,144919310,317232623,1529716973,(-238627978),17707771,18218297,275563040,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr40,_fqr41],[100,8908757200,6086758500,232579056660,39446384980,52145535420,48043049800,10000,32174803820,31723262300,59638227660,(-23862797800),1770777100,1821829700,27556304000,884143641,565049459]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr36,_fqr42],[1,89087572,60867585,3114205953,1173982261,571292578,127247661,480430498,100,317232623,1094959043,(-238627978),17707771,18218297,275563040,217378965,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr43],[6,534525432,365205510,16366526758,5304861846,3427755468,2067759756,2882582988,600,579677240,1903395738,5700238398,(-1431767868),106246626,109309782,1653378240,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr44],[12,1069050864,730411020,33892407996,12928432652,6855510936,4135519512,5765165976,1200,579677240,3806791476,12559831276,(-2863535736),212493252,218619564,3306756480,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr11,_fqr23,_fqr24,_fqr25,_fqr26,_fqr46,_fqr38],[86,7661531192,5234612310,186128890563,95395591737,41317022828,8600,3583584138,10876692050,32720351603,35530469726,(-21135221996),1522868306,1566773542,306607944,1246306066,37082574036]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr41],[1,89087572,60867585,2679448023,884143641,571292578,344626626,480430498,100,144919310,317232623,950039733,(-238627978),17707771,18218297,275563040,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr46,_fqr42],[2,178175144,121735170,5286436391,1478448662,852746536,979091872,960860996,200,634465246,1900079466,(-477255956),35415542,36436594,551126080,14491931,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr36,_fqr47],[1,89087572,60867585,2462069058,1173982261,571292578,127247661,480430498,100,317232623,1094959043,(-238627978),17707771,18218297,275563040,217378965,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr23,_fqr24,_fqr25,_fqr26,_fqr48,_fqr49,_fqr38],[4200,374167802400,255643857000,9157516051715,7533170424090,2017808091600,420000,175012248600,4005700450940,3335227242070,(-1144662638960),74372638200,76516847400,71212565680,60661350623,204759577,4783743079930]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr48,_fqr42],[11,979963292,669543435,31865096868,11609531081,5849460428,3790892886,5284735478,1100,3489558853,11609791543,(-2624907758),194785481,200401267,3031193440,43475793,115935448]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr23,_fqr24,_fqr25,_fqr26,_fqr48,_fqr50,_fqr38],[1240,110468589280,75475805400,2705363676485,2218287116220,595733817520,124000,51670282920,1181426314680,984081609860,(-337792009920),21957636040,22590688280,20946658600,17765234863,204759577,1406414917750]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr48,_fqr51],[11,979963292,669543435,31865096868,11609531081,5849460428,3790892886,5284735478,1100,3489558853,11609791543,(-2624907758),194785481,200401267,3031193440,43475793,115935448]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr23,_fqr24,_fqr25,_fqr26,_fqr48,_fqr52,_fqr38],[14640,1304242054080,891101444400,31914985265910,26203838208280,7033502490720,1464000,610042695120,13948452618480,11618511909960,(-3987860814440),259241767440,266715868080,247173608260,210933312378,204759577,16635681765060]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr23,_fqr24,_fqr25,_fqr26,_fqr48,_fqr53,_fqr38],[32240,2872183321280,1962370940400,70275980119740,57724607320200,15489079255520,3224000,1343427355920,30717084181680,25586121856360,(-8782592257920),570898537040,587357895280,544613123600,464762740516,204759577,36644596500760]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr26,_fqr32,_fqr54,_fqr55,_fqr38],[43,3830765596,2617306155,68009110880,100287799170,20658511414,4300,13641002789,8780237643,(-11147288238),761434153,783386771,443142592,11849210720,623153033,50690346043,43177569718]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr55,_fqr40],[1,89087572,60867585,2099770783,281453958,634465246,480430498,100,434757930,317232623,370362493,(-238627978),17707771,18218297,275563040,565049459,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr42],[10,890875720,608675850,29185648845,11739822610,5712925780,3446266260,4804304980,1000,3172326230,10949590430,(-2386279780),177077710,182182970,2755630400,43475793,101443517]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr51],[10,890875720,608675850,29185648845,11739822610,5712925780,3446266260,4804304980,1000,3172326230,10949590430,(-2386279780),177077710,182182970,2755630400,43475793,101443517]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr7,_fqr63,_fqr64,_fqr10,_fqr11,_fqr23,_fqr24,_fqr25,_fqr27],[344,30646124768,20938449240,1001669925129,545918969616,75308787177,165268091312,34400,3609922750,2776941640,20694862330,60167808127,475447530832,(-73625506452),6091473224,6267094168,3583584138]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr22,_fqr5,_fqr6,_fqr10,_fqr11,_fqr65,_fqr23,_fqr24,_fqr25,_fqr66,_fqr27],[24,2138101728,1460822040,74137047316,58446433170,14394529770,953771781,11530331952,2400,6363495462,34709197074,2524291659,(-6234500312),424986504,437239128,148531730,250017498]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr6,_fqr30,_fqr8,_fqr45,_fqr67,_fqr10,_fqr23,_fqr24,_fqr25,_fqr66,_fqr33],[12,1069050864,730411020,20251001072,10333574376,5765165976,1200,13139508516,500034996,1099583508,442127436,4135519512,(-6003493555),212493252,218619564,115935448,14878540236]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr4,_fqr5,_fqr6,_fqr30,_fqr8,_fqr31,_fqr10,_fqr11,_fqr23,_fqr24,_fqr25,_fqr40],[2,178175144,121735170,4764591025,562907916,703881033,960860996,200,869515860,13923379,69415787,565049459,740724986,(-477255956),35415542,36436594,28983862]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr8,_fqr45,_fqr10,_fqr11,_fqr23,_fqr24,_fqr25,_fqr46,_fqr38],[2,178175144,121735170,4321448433,306607944,2161458795,960860996,200,83339166,424076342,846503417,740724986,(-477255956),35415542,36436594,28983862,869515860]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr48,_fqr49,_fqr38],[20,1781751440,1217351700,53391380355,196808720,23947463240,9608609960,2000,6344652460,17803141420,(-4772559560),354155420,364365940,5511260800,106593317,183245303,10359918390]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr55,_fqr50,_fqr68,_fqr38],[10,890875720,608675850,22530747550,12740251480,4804304980,1000,3172326230,5236664650,(-2386279780),177077710,182182970,2755630400,5398954730,106593317,38325993,3581059440]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr48,_fqr55,_fqr52,_fqr38],[125,11135946500,7608448125,263833855450,171661081610,60053812250,12500,39654077875,61793402065,(-29828497250),2213471375,2277287125,34445380000,712019557,74816746245,183245303,64291376680]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr48,_fqr55,_fqr53,_fqr38],[260,23162768720,15825572100,553905287820,355295894840,124911929480,26000,82480481980,136153280900,(-62043274280),4604020460,4736757220,71646390400,1568958424,140372822980,183245303,132846486040]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr3,_fqr5,_fqr6,_fqr8,_fqr23,_fqr24,_fqr25,_fqr66,_fqr48,_fqr60,_fqr69,_fqr62,_fqr61],[300,26726271600,18260275500,409086430765,144541054680,144129149400,30000,12500874900,(-69495245930),5312331300,5465489100,418629494,3719635059,476168520900,291291362310,190339573800,685970712420]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr55,_fqr49,_fqr38],[15,1336313580,913013775,37778427280,20092463770,7206457470,1500,4758489345,12286422895,(-3579419670),265616565,273274455,4133445600,106593317,1451293215,110785648,8569388670]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr55,_fqr68,_fqr38],[15,1336313580,913013775,31131288400,22308176730,7206457470,1500,4758489345,7854996975,(-3579419670),265616565,273274455,4133445600,106593317,8098432095,110785648,8569388670]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr55,_fqr52,_fqr38],[95,8463319340,5782420575,196241612800,141285119290,45640897310,9500,30137099185,47532601215,(-22669657910),1682238245,1730738215,26178488800,712019557,55721495855,110785648,54272794910]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr4,_fqr5,_fqr6,_fqr31,_fqr11,_fqr23,_fqr24,_fqr25,_fqr32,_fqr54,_fqr55,_fqr53,_fqr38],[25,2227189300,1521689625,51977802040,37180294550,12010762450,2500,7930815575,13091661625,(-5965699450),442694275,455457425,6889076000,196119803,13497386825,13848206,14282314450]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr3,_fqr5,_fqr6,_fqr8,_fqr23,_fqr24,_fqr25,_fqr54,_fqr60,_fqr69,_fqr62,_fqr61,_fqr70],[1,89087572,60867585,1367110015,523666465,480430498,100,41669583,(-238627978),17707771,18218297,14491931,1587228403,1014435170,634465246,2454020839,80523873]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr22,_fqr5,_fqr7,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr26,_fqr27],[172,15323062384,10469224620,516356109312,293654347138,22133246841,10347431165,82634045656,3193432195,45605050811,237723765416,(-36812753226),3045736612,17200,3133547084,1388470820,1791792069]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr29,_fqr30,_fqr7,_fqr31,_fqr23,_fqr24,_fqr16,_fqr17,_fqr26,_fqr32,_fqr33],[4,356350288,243470340,7408392928,91178989044,89841014688,1921721992,21403344844,115935448,1268930492,(-9781840735),70831084,400,72873188,2229791488,1102252160,23633136332]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr30,_fqr31,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr32,_fqr37],[1,89087572,60867585,2896826988,1753659501,571292578,54788006,480430498,144919310,317232623,1529716973,(-238627978),17707771,100,18218297,275563040,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr4,_fqr5,_fqr30,_fqr8,_fqr31,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr46],[2,178175144,121735170,4039994475,562907916,703881033,960860996,869515860,13923379,69415787,565049459,740724986,(-477255956),35415542,200,36436594,28983862]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr5,_fqr31,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr32,_fqr36,_fqr47],[1,89087572,60867585,2462069058,1173982261,571292578,127247661,480430498,317232623,1094959043,(-238627978),17707771,100,18218297,275563040,217378965,14491931]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr4,_fqr5,_fqr30,_fqr31,_fqr10,_fqr23,_fqr24,_fqr16,_fqr17,_fqr26,_fqr32,_fqr48],[12,1069050864,730411020,19184156050,13907698590,1147368895,5765165976,13702939013,1237270353,2569521123,(-3282165230),212493252,1200,218619564,209314747,737235357,173903172]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr30,_fqr8,_fqr45,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr26,_fqr54],[62,5523429464,3773790270,112942134965,42376802570,29786690876,62729345713,2583514146,2734317064,21035581158,6980098050,(-15126204290),1097881802,6200,1129534414,165634827,898499722]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr4,_fqr5,_fqr7,_fqr63,_fqr64,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr27],[344,30646124768,20938449240,1001669925129,545918969616,75308787177,165268091312,3609922750,2776941640,20694862330,60167808127,475447530832,(-73625506452),6091473224,34400,6267094168,3583584138]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr5,_fqr64,_fqr10,_fqr11,_fqr65,_fqr23,_fqr24,_fqr16,_fqr17,_fqr66,_fqr71],[18,1603576296,1095616530,49282898732,41258259639,18483935391,8647748964,1402879938,3397519392,21573258390,1205667642,(-3703584964),318739878,1800,327929346,160013311,41669583]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr30,_fqr8,_fqr45,_fqr67,_fqr10,_fqr23,_fqr24,_fqr16,_fqr17,_fqr66,_fqr33],[12,1069050864,730411020,20251001072,10333574376,5765165976,13139508516,500034996,1099583508,442127436,4135519512,(-6003493555),212493252,1200,218619564,115935448,14878540236]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr30,_fqr8,_fqr45,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr66,_fqr48],[690,61470424680,41998633650,1299289363075,374318378850,331497043620,559592119410,28752012270,37803724140,237792371940,122642237670,(-155750991050),12218361990,69000,12570624930,1780462754,7328738259]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr28,_fqr5,_fqr30,_fqr8,_fqr45,_fqr10,_fqr11,_fqr23,_fqr24,_fqr16,_fqr17,_fqr66,_fqr54],[180,16035762960,10956165300,335581620635,106145360580,86477489640,169347544440,7500524940,9861841080,62032792680,27745083300,(-42400919950),3187398780,18000,3279293460,110423218,2442912753]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr5,_fqr6,_fqr7,_fqr31,_fqr11,_fqr65,_fqr72,_fqr73,_fqr74,_fqr32,_fqr26],[1,89087572,60867585,5444410326,19246702618,13168876335,480430498,100,28983862,317232623,3832527343,317232623,(-728173914),17707771,18218297,275563040,317232623]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr22,_fqr5,_fqr6,_fqr31,_fqr11,_fqr72,_fqr73,_fqr74,_fqr32,_fqr66],[3,267262716,182602755,7748505449,5695736433,3018151524,164364018,434757930,1441291494,300,951697869,3719635059,(-570964624),53123313,54654891,826689120,28983862]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr22,_fqr5,_fqr6,_fqr63,_fqr10,_fqr11,_fqr72,_fqr73,_fqr74,_fqr27],[4,356350288,243470340,12553967609,9641552541,1804961375,346823287,282613780,1921721992,400,74265865,1060582577,6032169812,(-940062232),70831084,72873188,41669583]⟩,⟨[_fqr0,_fqr1,_fqr20,_fqr2,_fqr21,_fqr28,_fqr4,_fqr22,_fqr5,_fqr6,_fqr63,_fqr10,_fqr11,_fqr76,_fqr77,_fqr27,_fqr74],[4,356350288,243470340,12553967609,9641552541,1804961375,346823287,282613780,1921721992,400,74265865,1060582577,6032169812,940062232,70831084,41669583,72873188]⟩,⟨[_fqr84,_fqr85,_fqr3,_fqr28,_fqr86,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr9,_fqr87,_fqr16,_fqr88,_fqr89,_fqr90,_fqr91],[1,60867585,1424889607,292573039,25735864,480430497,1,100,28983862,41669583,634465246,89087572,845874002,1294655360,17707771,634465247,18218297]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr87,_fqr16,_fqr88,_fqr89,_fqr90,_fqr93,_fqr94],[6,365205510,3526170646,3267728762,1562180762,1320402226,600,173903172,3306756480,250017498,534525432,7716048452,4241761514,106246626,5127193702,220790773,109309782]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr87,_fqr16,_fqr88,_fqr23,_fqr99,_fqr94,_fqr90],[6,365205510,3526170646,3267728762,1562180762,1320402226,600,173903172,3306756480,250017498,534525432,7716048452,4241761514,97949105,106246626,109309782,5127193702]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr88,_fqr23,_fqr99,_fqr102,_fqr90,_fqr103,_fqr94],[6,365205510,3526170646,3267728762,1562180762,1320402226,600,173903172,3306756480,250017498,4241761514,97949105,106246626,7716048452,5127193702,(-534525432),109309782]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr88,_fqr23,_fqr99,_fqr90,_fqr104,_fqr105,_fqr94],[6,365205510,3526170646,3267728762,1562180762,1320402226,600,173903172,3306756480,250017498,4241761514,97949105,106246626,5127193702,(-7537873308),178175144,109309782]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr88,_fqr23,_fqr99,_fqr90,_fqr106,_fqr107,_fqr94],[6,365205510,3526170646,3267728762,1562180762,1320402226,600,173903172,3306756480,250017498,4241761514,97949105,106246626,5127193702,7181523020,534525432,109309782]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr87,_fqr16,_fqr88,_fqr108,_fqr109,_fqr110,_fqr14,_fqr94],[6,3526170646,8394922464,1562180762,1320402226,600,173903172,3306756480,250017498,534525432,2588854750,4241761514,5127193702,220790773,106246626,365205510,109309782]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr132,_fqr88,_fqr117,_fqr134,_fqr136,_fqr129,_fqr135],[3,267262716,1763085323,1535915276,879039486,562252008,300,86951586,125008749,3223797964,2563596851,2120880757,97949105,1536432192,182602755,53123313,54654891]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr88,_fqr134,_fqr162,_fqr74,_fqr121,_fqr165,_fqr62],[6,534525432,365205510,8653364348,8394922464,1562180762,1320402226,600,173903172,250017498,4241761514,3072864384,97949105,106246626,109309782,5127193702,3806791476]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr67,_fqr134,_fqr162,_fqr74,_fqr121,_fqr174,_fqr175,_fqr176],[6,534525432,365205510,7767932160,4153160950,1562180762,1320402226,600,173903172,4241761514,3072864384,97949105,106246626,109309782,434970038,250017498,5127193702]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr8,_fqr88,_fqr134,_fqr192,_fqr17,_fqr127,_fqr62,_fqr201,_fqr202],[1,89087572,60867585,1002093316,2719555970,480430498,100,28983862,41669583,1587228403,512144064,(-93708668),17707771,18218297,634465246,1294666359,660201113]⟩]
private theorem _fqk14:FQ.allOk 16 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr84,_fqr1,_fqr85,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr88,_fqr134,_fqr192,_fqr17,_fqr127,_fqr62,_fqr201,_fqr203],[8,712700576,486940680,73572711044,10324070700,14167514684,800,231870896,333356664,29600479532,4097152512,(-2971145789),141662168,145746376,5075721968,19243236652,37220935148]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr88,_fqr134,_fqr192,_fqr17,_fqr127,_fqr62,_fqr204,_fqr205],[4,356350288,243470340,9122785622,1629148949,292573043,400,115935448,166678332,5178621440,2048576256,919831687,70831084,72873188,2537860984,2830434027,4593519350]⟩,⟨[_fqr282,_fqr1,_fqr20,_fqr3,_fqr155,_fqr29,_fqr6,_fqr7,_fqr8,_fqr324,_fqr317,_fqr321,_fqr55,_fqr62,_fqr322,_fqr291,_fqr325],[5,312387805,268894205,6895663686,690654983,779823693,500,129147615,185676100,1559567386,259048535,7098635780,5473421393,3199677315,832891525,1559567386,1559567386]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr87,_fqr16,_fqr97,_fqr83,_fqr331],[10,537788410,2866501070,5272964436,2544092672,3266109954,4220764278,4399101698,1000,258295230,371352200,2133118210,624775610,6163555888,533727799,518097070,5399228164]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr87,_fqr16,_fqr97,_fqr74,_fqr331],[10,537788410,2866501070,5272964436,2544092672,3266109954,4220764278,4399101698,1000,258295230,371352200,2133118210,624775610,6163555888,1051824869,518097070,5399228164]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr64,_fqr87,_fqr16,_fqr23,_fqr74,_fqr331],[10,537788410,2866501070,5272964436,5810202626,4220764278,4399101698,1000,258295230,371352200,9798329862,5399228164,624775610,6163555888,1051824869,518097070,5399228164]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr23,_fqr102,_fqr331,_fqr103,_fqr74],[10,537788410,2866501070,5272964436,2544092672,3266109954,4220764278,4399101698,1000,258295230,371352200,2133118210,1051824869,6163555888,5399228164,(-624775610),518097070]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr23,_fqr331,_fqr104,_fqr105,_fqr74],[30,1613365230,8599503210,15818893308,7632278016,9798329862,12662292834,13197305094,3000,774885690,1114056600,6399354630,3155474607,16197684492,(-17865892054),624775610,1554291210]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr23,_fqr331,_fqr106,_fqr107,_fqr74],[10,537788410,2866501070,5272964436,2544092672,3266109954,4220764278,4399101698,1000,258295230,371352200,2133118210,1051824869,5399228164,5538780278,624775610,518097070]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr28,_fqr5,_fqr13,_fqr8,_fqr63,_fqr67,_fqr64,_fqr87,_fqr88,_fqr108,_fqr113,_fqr112,_fqr76,_fqr74],[1,53778841,2158744814,744659859,17833742,100,37135220,25829523,562446894,25829523,62477561,385606957,463490044,73127327,1089761969,166431644,51809707]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr28,_fqr5,_fqr13,_fqr8,_fqr63,_fqr67,_fqr64,_fqr87,_fqr88,_fqr108,_fqr113,_fqr112,_fqr114,_fqr74],[1,53778841,2158744814,744659859,17833742,100,37135220,25829523,562446894,25829523,62477561,385606957,463490044,73127327,1089761969,166431644,51809707]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr28,_fqr5,_fqr13,_fqr8,_fqr63,_fqr67,_fqr64,_fqr87,_fqr88,_fqr108,_fqr113,_fqr112,_fqr116,_fqr74],[1,53778841,2158744814,744659859,17833742,100,37135220,25829523,562446894,25829523,62477561,385606957,463490044,73127327,1089761969,166431644,51809707]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr117,_fqr14,_fqr335,_fqr336,_fqr115],[3,187432683,520546463,787946330,53501226,300,77488569,111405660,1696995069,3821325349,339403858,(-1377271176),779807693,161336523,1349807041,1349807041,155429121]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr117,_fqr14,_fqr336,_fqr335,_fqr115],[3,187432683,520546463,787946330,53501226,300,77488569,111405660,1696995069,3821325349,339403858,(-1377271176),779807693,161336523,1349807041,1349807041,155429121]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr117,_fqr337,_fqr124,_fqr336,_fqr17],[3,187432683,520546463,787946330,53501226,300,77488569,111405660,1696995069,3821325349,339403858,(-1377271176),779807693,1349807041,161336523,1349807041,155429121]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr117,_fqr124,_fqr336,_fqr337,_fqr17],[3,187432683,520546463,787946330,53501226,300,77488569,111405660,1696995069,3821325349,339403858,(-1377271176),779807693,161336523,1349807041,1349807041,155429121]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr124,_fqr336,_fqr337,_fqr17],[3,187432683,520546463,841447556,726306467,779807693,300,77488569,111405660,1696995069,3821325349,339403858,182344210,161336523,1349807041,1349807041,155429121]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr67,_fqr16,_fqr88,_fqr333,_fqr117,_fqr124,_fqr336,_fqr338,_fqr17],[3,187432683,520546463,787946330,53501226,300,77488569,111405660,1696995069,3821325349,339403858,(-1377271176),779807693,161336523,1349807041,1349807041,155429121]⟩,⟨[_fqr330,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr9,_fqr132,_fqr87,_fqr88,_fqr333,_fqr117,_fqr143,_fqr341,_fqr102,_fqr342,_fqr336],[3,2533722525,53501226,300,77488569,111405660,637005429,529994820,187432683,859950321,(-740265747),567472550,1012894589,161336523,498308928,155429121,472194765]⟩,⟨[_fqr330,_fqr1,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr16,_fqr88,_fqr157,_fqr343,_fqr72,_fqr14,_fqr74],[6,374865366,9757928650,2773612523,4160351668,4267354120,600,154977138,222811320,1279870926,4951161268,1719900642,4069732753,(-4053483449),1445041472,322673046,310858242]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr92,_fqr16,_fqr343,_fqr162,_fqr115,_fqr175,_fqr351],[10,624775610,537788410,2866501070,5272964436,410974462,4220764278,4399101698,1000,258295230,6399354630,5538780278,(-5399228164),1051824869,518097070,371352200,5399228164]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr64,_fqr16,_fqr343,_fqr177,_fqr14,_fqr81],[10,624775610,2866501070,5272964436,5810202626,4220764278,4399101698,1000,258295230,371352200,9798329862,5399228164,5538780278,(-5399228164),1051824869,537788410,518097070]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr155,_fqr13,_fqr7,_fqr8,_fqr16,_fqr346,_fqr343,_fqr192,_fqr17,_fqr193,_fqr62,_fqr55,_fqr194],[4,249910244,215115364,1149646268,3047895804,400,103318092,148540880,1015360352,1559615386,(-1559615386),320717301,207238828,3706342280,2559741852,635711388,2706215814]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr16,_fqr88,_fqr343,_fqr192,_fqr17,_fqr62,_fqr60,_fqr69],[10,624775610,537788410,8139465506,4220764278,4399101698,1000,258295230,371352200,5538780278,2866501070,(-5399228164),1051824869,518097070,6399354630,(-3277475532),(-5399228164)]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr92,_fqr16,_fqr343,_fqr192,_fqr17,_fqr175,_fqr351],[10,624775610,537788410,2866501070,5272964436,410974462,4220764278,4399101698,1000,258295230,6399354630,5538780278,(-5399228164),1051824869,518097070,371352200,5399228164]⟩,⟨[_fqr330,_fqr1,_fqr218,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr64,_fqr16,_fqr343,_fqr220,_fqr221,_fqr14,_fqr25,_fqr27,_fqr223],[3,187432683,10090341216,22689257926,2406099236,53501226,300,49637154,547097413,4049976333,(-2813939574),6824447553,(-622831944),161336523,155429121,27851415,11089548612]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr27,_fqr62,_fqr244,_fqr230,_fqr245],[40,2499102440,24264713540,196035337336,713349680,4000,12798709260,46636122720,12806204955,2151153640,2072388280,68741729320,2559741852,17507117216,8753558608,1526560932,171978109580]⟩,⟨[_fqr330,_fqr1,_fqr21,_fqr5,_fqr13,_fqr88,_fqr343,_fqr246,_fqr134,_fqr221,_fqr14,_fqr25,_fqr27,_fqr247,_fqr62,_fqr244,_fqr248],[4,249910244,19514268508,71334968,400,26388441440,516590460,7732896540,34068637500,(-8957960529),215115364,207238828,103318092,9259457472,2056023908,264731488,29862756868]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr27,_fqr247,_fqr62,_fqr244,_fqr245],[2,124955122,1594875910,6138020630,35667484,200,258295230,1568525670,354080073,107557682,103619414,3437086466,51659046,763280466,1028011954,132365744,4400862916]⟩,⟨[_fqr330,_fqr1,_fqr21,_fqr5,_fqr13,_fqr7,_fqr88,_fqr343,_fqr246,_fqr134,_fqr221,_fqr14,_fqr25,_fqr27,_fqr247,_fqr62,_fqr248],[2,124955122,7788193812,35667484,200,33091436,11225280278,92838050,3154982396,13857540894,(-3713740807),107557682,103619414,18567610,4249177222,1094194826,13194078044]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr27,_fqr247,_fqr62,_fqr245,_fqr249],[2,124955122,1594875910,6138020630,35667484,200,258295230,1568525670,354080073,107557682,103619414,3437086466,51659046,763280466,1028011954,4400862916,132365744]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr63,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr247,_fqr62,_fqr245,_fqr254],[2,124955122,1801512094,2056955996,35667484,200,51659046,51659046,1155253302,199102935,107557682,103619414,3437086466,1176552834,1131330046,2127864892,74270440]⟩]
private theorem _fqk15:FQ.allOk 16 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr330,_fqr1,_fqr5,_fqr13,_fqr7,_fqr63,_fqr92,_fqr352,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr27,_fqr351,_fqr194],[109,6810054149,1943877878,10900,1307944356,495538906,59633618017,77531073891,151661590109,50529353599,(-23620638444),5861893669,5647258063,187321212397,1011934745,86486844195,114331148185]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr63,_fqr92,_fqr343,_fqr246,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr27,_fqr201],[5,312387805,8735363733,1447393635,89168710,500,82728590,2735487065,314823715,1472419866,9149164919,(-1203510420),268894205,259048535,8592716165,46419025,4042449751]⟩,⟨[_fqr330,_fqr1,_fqr218,_fqr21,_fqr22,_fqr5,_fqr13,_fqr31,_fqr343,_fqr220,_fqr134,_fqr221,_fqr14,_fqr25,_fqr32,_fqr353,_fqr223],[2,124955122,1715056536,6857099358,239045380,35667484,200,639935463,19249850,2573546456,1090434910,(-487840426),107557682,103619414,565665023,25829523,2288356750]⟩,⟨[_fqr330,_fqr1,_fqr5,_fqr13,_fqr31,_fqr88,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr32,_fqr354,_fqr353,_fqr247,_fqr257],[62,3873608782,1105692004,6200,19837999353,2332729720,93068508008,218747007526,(-34673688886),3334288142,3212201834,104216950726,17535615713,65510720198,2755778781,50071143284,3910127136]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr31,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr32,_fqr354,_fqr247,_fqr265],[2,124955122,1853171140,3658386422,35667484,200,639935463,779807693,2611550596,(-229545196),107557682,103619414,3437086466,565665023,779807693,2059678619,51659046]⟩,⟨[_fqr330,_fqr1,_fqr3,_fqr5,_fqr13,_fqr31,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr32,_fqr266,_fqr364,_fqr365,_fqr366],[18,1124596098,15737154152,321007356,1800,5759419167,7038318900,23544054690,(-4390563834),968019138,932574726,27221396218,5090985207,12584465878,11583186024,16296847854,232465707]⟩,⟨[_fqr330,_fqr1,_fqr3,_fqr5,_fqr13,_fqr31,_fqr352,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr32,_fqr266,_fqr247,_fqr367],[18,1124596098,7607628212,321007356,1800,5759419167,10103045988,27984480894,25024194726,(-4390563834),968019138,932574726,38311202230,5090985207,2728109896,2220210054,232465707]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr5,_fqr13,_fqr31,_fqr88,_fqr352,_fqr343,_fqr134,_fqr221,_fqr14,_fqr25,_fqr55,_fqr32,_fqr368,_fqr369],[6,374865366,6074619232,107002452,600,1919806389,10061632176,5927423848,16267315836,11980741910,(-2238406968),322673046,310858242,249627222,1696995069,2289841398,154977138]⟩,⟨[_fqr330,_fqr1,_fqr3,_fqr5,_fqr13,_fqr8,_fqr88,_fqr343,_fqr220,_fqr134,_fqr221,_fqr14,_fqr25,_fqr60,_fqr69,_fqr62,_fqr353],[6,374865366,4008257392,107002452,600,222811320,1719900642,2346106300,5432282618,7848018230,(-1463521278),322673046,310858242,(-13137771716),1571220610,3839612778,77488569]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr5,_fqr13,_fqr63,_fqr67,_fqr64,_fqr88,_fqr352,_fqr343,_fqr220,_fqr134,_fqr116,_fqr74,_fqr27],[27,1686894147,1452028707,25881251580,481511034,2700,446734386,788652042,4660992703,22726318654,13286717704,36899208470,4556175973,34852671459,6498956268,1398862089,250662735]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr21,_fqr5,_fqr13,_fqr31,_fqr343,_fqr220,_fqr134,_fqr116,_fqr74,_fqr32,_fqr354,_fqr353],[6,374865366,322673046,148680032,3859577360,5132988634,107002452,600,1919806389,2346106300,3861062008,7848018230,1463521278,310858242,1696995069,1571220610,77488569]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr5,_fqr13,_fqr31,_fqr67,_fqr88,_fqr343,_fqr220,_fqr246,_fqr134,_fqr116,_fqr74,_fqr32,_fqr372],[6,374865366,322673046,2458486012,107002452,600,1461097962,917416854,1741349872,(-774885690),2300566013,1560495995,7848018230,1463521278,310858242,1238286642,77488569]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr352,_fqr343,_fqr134,_fqr116,_fqr74,_fqr32,_fqr368,_fqr369],[6,374865366,322673046,5824992010,249627222,107002452,600,1919806389,10311259398,5927423848,16267315836,11980741910,2238406968,310858242,1696995069,2289841398,154977138]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr5,_fqr13,_fqr63,_fqr67,_fqr64,_fqr88,_fqr352,_fqr343,_fqr220,_fqr134,_fqr274,_fqr27,_fqr74],[27,1686894147,1452028707,25881251580,481511034,2700,446734386,788652042,4660992703,22726318654,13286717704,36899208470,4556175973,34852671459,6498956268,250662735,1398862089]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr21,_fqr5,_fqr13,_fqr31,_fqr343,_fqr220,_fqr134,_fqr274,_fqr32,_fqr354,_fqr353,_fqr74],[6,374865366,322673046,148680032,3859577360,5132988634,107002452,600,1919806389,2346106300,3861062008,7848018230,1463521278,1696995069,1571220610,77488569,310858242]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr22,_fqr5,_fqr13,_fqr31,_fqr352,_fqr343,_fqr134,_fqr274,_fqr32,_fqr266,_fqr372,_fqr55,_fqr74],[18,1124596098,968019138,5264073155,1110105027,321007356,1800,5759419167,10473080997,27984480894,23544054690,4390563834,5090985207,2111384881,232465707,37694477215,932574726]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr352,_fqr343,_fqr134,_fqr274,_fqr32,_fqr368,_fqr369,_fqr74],[6,374865366,322673046,5824992010,249627222,107002452,600,1919806389,10311259398,5927423848,16267315836,11980741910,2238406968,1696995069,2289841398,154977138,310858242]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr343,_fqr275,_fqr103,_fqr81,_fqr276],[10,537788410,2866501070,5272964436,2544092672,3266109954,4220764278,4399101698,1000,258295230,371352200,2133118210,(-5399228164),(-6163555888),(-624775610),518097070,1051824869]⟩,⟨[_fqr330,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr64,_fqr343,_fqr275,_fqr103,_fqr81,_fqr277,_fqr14],[10,2866501070,5272964436,5810202626,4220764278,4399101698,1000,258295230,371352200,9798329862,5399228164,(-5399228164),(-6163555888),(-624775610),518097070,1051824869,537788410]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr64,_fqr352,_fqr343,_fqr220,_fqr275,_fqr103,_fqr81,_fqr278,_fqr55,_fqr27],[3,161336523,2289624364,2406099236,53501226,300,49637154,547097413,1290416968,3463410566,547097413,3155623392,(-187432683),155429121,622831944,2420142634,27851415]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr5,_fqr13,_fqr31,_fqr343,_fqr220,_fqr275,_fqr103,_fqr81,_fqr278,_fqr32,_fqr354,_fqr353],[6,322673046,148680032,3859577360,5132988634,107002452,600,1919806389,2346106300,3861062008,7473152864,(-374865366),310858242,1463521278,1696995069,1571220610,77488569]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr352,_fqr343,_fqr220,_fqr275,_fqr103,_fqr81,_fqr278,_fqr32,_fqr266,_fqr372],[322,17316786802,311902669704,5742464924,32200,5688720398,103029609543,63200029500,176458158460,153491498926,249359993088,(-20117774642),16682725654,50098706596,91072068703,34311214598,1314193004]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr352,_fqr343,_fqr275,_fqr103,_fqr81,_fqr278,_fqr32,_fqr368,_fqr369],[6,322673046,5824992010,249627222,107002452,600,1919806389,10311259398,5927423848,16267315836,11605876544,(-374865366),310858242,2238406968,1696995069,2289841398,154977138]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr343,_fqr104,_fqr105,_fqr81,_fqr280],[30,1613365230,8599503210,15818893308,7632278016,9798329862,12662292834,13197305094,3000,774885690,1114056600,6399354630,(-16197684492),(-17865892054),624775610,1554291210,3155474607]⟩,⟨[_fqr330,_fqr2,_fqr3,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr64,_fqr352,_fqr220,_fqr104,_fqr105,_fqr81,_fqr373,_fqr14],[3,1233598014,2080714701,611874486,665375712,300,77488569,111405660,1443022848,1120943079,373647693,343295943,(-41643079),62477561,155429121,(-11629938),161336523]⟩,⟨[_fqr330,_fqr85,_fqr3,_fqr5,_fqr13,_fqr63,_fqr31,_fqr67,_fqr64,_fqr88,_fqr352,_fqr343,_fqr220,_fqr104,_fqr105,_fqr81,_fqr281],[27,1452028707,11760584175,481511034,2700,697397121,1002650940,231623742,5013777293,17731631564,9294681554,23567664490,5855908673,23033132001,562298049,1398862089,4493654388]⟩,⟨[_fqr330,_fqr85,_fqr2,_fqr3,_fqr21,_fqr22,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr64,_fqr87,_fqr343,_fqr220,_fqr107,_fqr81],[3,161336523,859950321,2423349226,2446147592,138373091,635134362,688635588,300,77488569,111405660,639935463,21285707,(-778308554),1051824869,166146976,155429121]⟩]
private theorem _fqk16:FQ.allOk 16 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr87,_fqr16,_fqr97,_fqr89,_fqr98,_fqr91],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1336313580,9035733726,456547038,265616565,7690790553,273274455]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr87,_fqr16,_fqr97,_fqr89,_fqr98,_fqr94],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1336313580,9035733726,729821493,265616565,7690790553,273274455]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr87,_fqr16,_fqr23,_fqr99,_fqr94,_fqr98],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1336313580,9035733726,1526671188,265616565,273274455,7690790553]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr23,_fqr99,_fqr102,_fqr98,_fqr103,_fqr94],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1526671188,265616565,9035733726,7690790553,(-1336313580),273274455]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr23,_fqr99,_fqr98,_fqr104,_fqr105,_fqr94],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1526671188,265616565,7690790553,(-8590295866),445437860,273274455]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr23,_fqr99,_fqr98,_fqr106,_fqr107,_fqr94],[15,913013775,19419830400,5255708673,2822309849,4518464323,1341855054,5864602416,1500,434757930,625043745,3172326230,1526671188,265616565,7690790553,7699420146,1336313580,273274455]⟩,⟨[_fqr84,_fqr85,_fqr3,_fqr5,_fqr13,_fqr111,_fqr92,_fqr31,_fqr67,_fqr96,_fqr87,_fqr16,_fqr88,_fqr108,_fqr112,_fqr110,_fqr76,_fqr94],[1,60867585,1557467067,480430498,100,28983862,229569175,41669583,234605319,28983862,89087572,95473306,1323639222,518529798,1008007457,17707771,204799705,18218297]⟩,⟨[_fqr84,_fqr85,_fqr3,_fqr5,_fqr13,_fqr111,_fqr92,_fqr31,_fqr67,_fqr96,_fqr87,_fqr88,_fqr108,_fqr113,_fqr112,_fqr114,_fqr115,_fqr94],[1,60867585,1652940373,480430498,100,28983862,325042481,41669583,139132013,28983862,89087572,1419112528,423056492,95473306,1008007457,151676392,17707771,18218297]⟩,⟨[_fqr84,_fqr85,_fqr3,_fqr5,_fqr13,_fqr111,_fqr92,_fqr31,_fqr67,_fqr96,_fqr87,_fqr88,_fqr108,_fqr113,_fqr112,_fqr116,_fqr99,_fqr94],[1,60867585,1652940373,480430498,100,28983862,325042481,41669583,139132013,28983862,89087572,1419112528,423056492,95473306,1008007457,151676392,17707771,18218297]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr16,_fqr88,_fqr117,_fqr14,_fqr122,_fqr118,_fqr123,_fqr121],[6,534525432,3526170646,3071830552,1758078972,1124504016,600,173903172,3306756480,250017498,7181523020,4241761514,195898210,365205510,2563596851,106246626,2563596851,109309782]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr16,_fqr88,_fqr117,_fqr14,_fqr118,_fqr123,_fqr122,_fqr121],[6,534525432,3526170646,3071830552,1758078972,1124504016,600,173903172,3306756480,250017498,7181523020,4241761514,195898210,365205510,106246626,2563596851,2563596851,109309782]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr16,_fqr88,_fqr117,_fqr128,_fqr124,_fqr125,_fqr123,_fqr127],[6,534525432,3526170646,3071830552,1758078972,1124504016,600,173903172,3306756480,250017498,7181523020,4241761514,195898210,2563596851,365205510,106246626,2563596851,109309782]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr16,_fqr88,_fqr117,_fqr124,_fqr125,_fqr123,_fqr128,_fqr127],[6,534525432,3526170646,3071830552,1758078972,1124504016,600,173903172,3306756480,250017498,7181523020,4241761514,195898210,365205510,106246626,2563596851,2563596851,109309782]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr92,_fqr31,_fqr16,_fqr88,_fqr117,_fqr124,_fqr129,_fqr123,_fqr131,_fqr127],[6,534525432,3526170646,3071830552,1758078972,1124504016,600,173903172,3306756480,250017498,7181523020,4241761514,195898210,365205510,106246626,2563596851,2563596851,109309782]⟩,⟨[_fqr84,_fqr1,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr88,_fqr156,_fqr157,_fqr158,_fqr72,_fqr14,_fqr159,_fqr94],[6,534525432,26314678305,6474122533,2272948179,600,173903172,250017498,1268930492,6548753942,11309810831,3541878671,8672464709,(-4810809163),2345161417,365205510,106246626,109309782]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr31,_fqr96,_fqr16,_fqr156,_fqr158,_fqr162,_fqr74,_fqr121,_fqr163,_fqr164],[18,1603576296,1095616530,4216659682,5641888978,450369286,1800,521709516,750052494,3306756480,11234188464,6919634328,(-10226390808),1998245783,318739878,327929346,30223430808,28561027234]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr156,_fqr158,_fqr177,_fqr14,_fqr25,_fqr178],[15,1336313580,23938294723,2079099404,2822309849,3176609269,1346138093,1500,434757930,625043745,3172326230,7699420146,4518464323,(-7690790553),1526671188,913013775,265616565,273274455]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr3,_fqr155,_fqr13,_fqr7,_fqr8,_fqr16,_fqr156,_fqr158,_fqr192,_fqr17,_fqr127,_fqr193,_fqr62,_fqr194,_fqr55],[4,356350288,243470340,1169423356,719082460,400,115935448,166678332,592228196,1320402226,(-1320402226),285366441,70831084,72873188,7716482424,2537860984,6499023666,1067304708]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr92,_fqr16,_fqr158,_fqr192,_fqr17,_fqr127,_fqr175,_fqr208,_fqr203,_fqr209],[24,2138101728,1460822040,13514776408,1371732568,12902064520,2400,695612688,15227165904,15837772888,(-14064615212),2002836319,424986504,437239128,1000069992,14064615212,8796751636,31071728640]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr92,_fqr158,_fqr134,_fqr192,_fqr17,_fqr127,_fqr205,_fqr55,_fqr216,_fqr217],[16,1425401152,973881360,21547877420,26117801008,7686887968,1600,297063460,8484660616,833391660,9861088344,1766509509,283324336,291492752,19730526068,25395654448,166678332,8484660616]⟩,⟨[_fqr84,_fqr1,_fqr218,_fqr21,_fqr95,_fqr5,_fqr13,_fqr7,_fqr96,_fqr219,_fqr220,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr223],[12,1069050864,1090976359,44766177502,2669291051,5765165976,1200,222797595,2121165154,1388470820,15422938296,591845488,(-2374591506),730411020,212493252,218619564,125008749,18640355244]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr62,_fqr244,_fqr230,_fqr245],[10,890875720,246595800,57649891508,4804304980,1000,15872284030,3172326230,11466093100,3092660775,608675850,177077710,182182970,634465246,4242330308,2121165154,344626626,41497599660]⟩,⟨[_fqr84,_fqr1,_fqr21,_fqr5,_fqr13,_fqr88,_fqr158,_fqr246,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr247,_fqr62,_fqr244,_fqr248],[8,712700576,53268834012,3843443984,800,65966661236,1159354480,17231016956,75339929296,(-20098522453),486940680,141662168,145746376,231870896,19988029964,3945266848,594126920,68120576596]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr247,_fqr62,_fqr244,_fqr245],[4,356350288,787891572,16443125384,1921721992,400,6348913612,579677240,3207930736,720124371,243470340,70831084,72873188,115935448,1378506504,1972633424,297063460,9017254092]⟩,⟨[_fqr84,_fqr1,_fqr21,_fqr5,_fqr13,_fqr7,_fqr88,_fqr158,_fqr246,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr247,_fqr62,_fqr248],[32,2850802304,177724784308,15373775936,3200,594126920,228516093204,1666783320,56150339044,244323532864,(-66654904787),1947762720,566648672,582985504,333356664,73119660276,16969321232,241290643084]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr247,_fqr62,_fqr245,_fqr249],[4,356350288,787891572,16443125384,1921721992,400,6348913612,579677240,3207930736,720124371,243470340,70831084,72873188,115935448,1378506504,1972633424,9017254092,297063460]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr111,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr247,_fqr62,_fqr245,_fqr254],[4,356350288,1251633364,7284224992,1921721992,400,115935448,6348913612,115935448,2280447152,372318027,243470340,70831084,72873188,2305990088,2204504320,3916094380,166678332]⟩,⟨[_fqr84,_fqr1,_fqr5,_fqr13,_fqr7,_fqr67,_fqr88,_fqr219,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr174,_fqr208,_fqr194],[32,2850802304,15373775936,3200,594126920,31318367527,19472941369,23902847795,41127835456,3032889780,(-6332244016),1947762720,566648672,582985504,333356664,14349046295,32247491249,47525661266]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr5,_fqr13,_fqr111,_fqr67,_fqr88,_fqr158,_fqr246,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr216,_fqr174,_fqr201],[20,1781751440,46806273341,9608609960,2000,371329325,24132830085,7611737975,1413068900,5749556032,36067243208,(-4700311160),1217351700,354155420,364365940,208347915,13527004315,15612723152]⟩,⟨[_fqr84,_fqr1,_fqr218,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr220,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr32,_fqr255,_fqr223],[1,89087572,26969635,3363900347,480430498,100,317232623,571292578,144919310,1094959043,801982684,(-238627978),60867585,17707771,18218297,275563040,14491931,750332417]⟩,⟨[_fqr84,_fqr1,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr32,_fqr256,_fqr255,_fqr247,_fqr257,_fqr55],[62,5523429464,29786690876,6200,19668422626,58376514112,97002438828,225757809624,(-36424419146),3773790270,1097881802,1129534414,17084908480,66387957098,3061448173,44495838890,4325896902,40031646874]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr32,_fqr256,_fqr247,_fqr265],[2,178175144,683784406,5439111940,960860996,200,634465246,3174456806,660201113,2344690354,(-187417336),121735170,35415542,36436594,551126080,660201113,1929131605,57967724]⟩]
private theorem _fqk17:FQ.allOk 17 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr84,_fqr1,_fqr3,_fqr95,_fqr5,_fqr13,_fqr31,_fqr219,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr32,_fqr266,_fqr267,_fqr55],[9,801788148,2305750063,246546027,4323874482,900,2855093607,5106090858,13767452757,11719838658,(-2147651802),547808265,159369939,163964673,2480067360,3846964646,130427379,20740567853]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr158,_fqr134,_fqr221,_fqr14,_fqr115,_fqr222,_fqr32,_fqr271,_fqr272],[1,89087572,1359925081,832671907,480430498,100,317232623,2419900310,981188925,2743859459,2075107282,(-383547288),60867585,17707771,18218297,275563040,344626626,28983862]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr111,_fqr96,_fqr88,_fqr219,_fqr158,_fqr220,_fqr134,_fqr116,_fqr273,_fqr94,_fqr216],[12,1069050864,730411020,12058497596,3535087887,5765165976,1200,222797595,2121165154,10223295826,5898087762,16420939472,1675569964,15395256664,2820186696,212493252,218619564,125008749]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr220,_fqr134,_fqr116,_fqr273,_fqr94,_fqr32,_fqr256,_fqr255],[3,267262716,182602755,2920420763,2588376871,1441291494,300,951697869,213212900,1185090347,1784212295,3906612886,715883934,53123313,54654891,826689120,750332417,43475793]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr220,_fqr246,_fqr134,_fqr116,_fqr273,_fqr94,_fqr32,_fqr266,_fqr267],[6,534525432,365205510,3231362019,2882582988,600,1903395738,4918221913,289838620,1803657003,1474928967,7813225772,1431767868,106246626,109309782,1653378240,870447787,86951586]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr158,_fqr134,_fqr116,_fqr273,_fqr94,_fqr32,_fqr271,_fqr272],[1,89087572,60867585,1359925081,832671907,480430498,100,317232623,2419900310,981188925,2743859459,2075107282,383547288,17707771,18218297,275563040,344626626,28983862]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr111,_fqr96,_fqr88,_fqr219,_fqr158,_fqr220,_fqr134,_fqr99,_fqr274,_fqr216,_fqr94],[12,1069050864,730411020,12058497596,3535087887,5765165976,1200,222797595,2121165154,10223295826,5898087762,16420939472,1675569964,15395256664,212493252,2820186696,125008749,218619564]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr220,_fqr134,_fqr99,_fqr274,_fqr32,_fqr256,_fqr255,_fqr94],[3,267262716,182602755,2920420763,2588376871,1441291494,300,951697869,213212900,1185090347,1784212295,3906612886,53123313,715883934,826689120,750332417,43475793,54654891]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr3,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr220,_fqr246,_fqr134,_fqr99,_fqr274,_fqr32,_fqr266,_fqr267,_fqr94],[6,534525432,365205510,3231362019,2882582988,600,1903395738,4918221913,289838620,1803657003,1474928967,7813225772,106246626,1431767868,1653378240,870447787,86951586,109309782]⟩,⟨[_fqr84,_fqr1,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr158,_fqr134,_fqr99,_fqr274,_fqr32,_fqr271,_fqr272,_fqr94],[1,89087572,60867585,1359925081,832671907,480430498,100,317232623,2419900310,981188925,2743859459,2075107282,17707771,383547288,275563040,344626626,28983862,18218297]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr156,_fqr158,_fqr275,_fqr103,_fqr25,_fqr178,_fqr276],[15,913013775,23938294723,2079099404,2822309849,3176609269,1346138093,1500,434757930,625043745,3172326230,4518464323,(-7690790553),(-9035733726),(-1336313580),265616565,273274455,1526671188]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr156,_fqr158,_fqr275,_fqr103,_fqr25,_fqr178,_fqr277,_fqr14],[15,23938294723,2079099404,2822309849,3176609269,1346138093,1500,434757930,625043745,3172326230,4518464323,(-7690790553),(-9035733726),(-1336313580),265616565,273274455,1526671188,913013775]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr13,_fqr7,_fqr96,_fqr88,_fqr219,_fqr158,_fqr220,_fqr275,_fqr103,_fqr25,_fqr178,_fqr278,_fqr279],[18,1095616530,18006646504,12769203165,8647748964,1800,480039933,3667892866,10230646924,4725149033,10715902148,3667892866,10146225020,(-1603576296),318739878,327929346,2103451854,41669583]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr158,_fqr220,_fqr275,_fqr103,_fqr25,_fqr178,_fqr278,_fqr32,_fqr256,_fqr255],[3,182602755,2920420763,2588376871,1441291494,300,951697869,213212900,1185090347,1784212295,3639350170,(-267262716),53123313,54654891,715883934,826689120,750332417,43475793]⟩,⟨[_fqr84,_fqr85,_fqr3,_fqr5,_fqr13,_fqr7,_fqr31,_fqr219,_fqr158,_fqr220,_fqr275,_fqr103,_fqr25,_fqr178,_fqr278,_fqr32,_fqr266,_fqr267],[805,48998405925,907046133968,386746550890,80500,18686017628,255372261515,92082297815,253016937035,417824697390,478265158870,(-71715495460),14254755655,14665729085,98665434150,221828247200,347120012325,2322995641]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr21,_fqr5,_fqr13,_fqr31,_fqr88,_fqr219,_fqr158,_fqr275,_fqr103,_fqr25,_fqr178,_fqr278,_fqr32,_fqr271,_fqr272],[1,60867585,1359925081,832671907,480430498,100,317232623,2419900310,981188925,2743859459,1986019710,(-89087572),17707771,18218297,383547288,275563040,344626626,28983862]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr21,_fqr155,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr156,_fqr158,_fqr104,_fqr105,_fqr25,_fqr178,_fqr280],[15,913013775,23938294723,2079099404,2822309849,3176609269,1346138093,1500,434757930,625043745,3172326230,4518464323,(-7690790553),(-8590295866),445437860,265616565,273274455,1526671188]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr219,_fqr156,_fqr158,_fqr220,_fqr104,_fqr105,_fqr25,_fqr178,_fqr14],[24,36173296962,7844671907,4123658803,1589358979,2400,695612688,1000069992,5075721968,2192911237,2908657085,(-1405645342),3756423862,(-716879248),712700576,424986504,437239128,1460822040]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr5,_fqr13,_fqr8,_fqr111,_fqr45,_fqr96,_fqr88,_fqr219,_fqr158,_fqr220,_fqr104,_fqr105,_fqr25,_fqr178,_fqr281],[6,365205510,4275712978,2882582988,600,250017498,173903172,585080829,1463957435,5935131935,2269009581,5516974480,531070262,4674424732,178175144,106246626,109309782,910058352]⟩,⟨[_fqr84,_fqr85,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr87,_fqr219,_fqr156,_fqr158,_fqr220,_fqr107,_fqr25,_fqr178],[24,1460822040,36173296962,7844671907,4123658803,1589358979,2400,695612688,1000069992,5075721968,708521904,2192911237,2908657085,(-1405645342),3756423862,1429579824,424986504,437239128]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr8,_fqr64,_fqr16,_fqr333,_fqr117,_fqr14,_fqr334,_fqr122,_fqr115],[10,624775610,2866501070,5094627016,2544092672,3266109954,178337420,1000,258295230,371352200,2133118210,5538780278,(-4590903920),4399101698,537788410,1349807041,1349807041,518097070]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr8,_fqr64,_fqr16,_fqr333,_fqr117,_fqr124,_fqr334,_fqr128,_fqr17],[10,624775610,2866501070,5094627016,2544092672,3266109954,178337420,1000,258295230,371352200,2133118210,5538780278,(-4590903920),4399101698,537788410,1349807041,1349807041,518097070]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr8,_fqr64,_fqr16,_fqr333,_fqr117,_fqr124,_fqr334,_fqr131,_fqr17],[10,624775610,2866501070,5094627016,2544092672,3266109954,178337420,1000,258295230,371352200,2133118210,5538780278,(-4590903920),4399101698,537788410,1349807041,1349807041,518097070]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr8,_fqr64,_fqr16,_fqr333,_fqr117,_fqr131,_fqr124,_fqr334,_fqr17],[10,624775610,2866501070,5094627016,2544092672,3266109954,178337420,1000,258295230,371352200,2133118210,5538780278,(-4590903920),4399101698,1349807041,537788410,1349807041,518097070]⟩,⟨[_fqr330,_fqr1,_fqr2,_fqr3,_fqr283,_fqr5,_fqr13,_fqr7,_fqr8,_fqr45,_fqr64,_fqr333,_fqr117,_fqr143,_fqr144,_fqr134,_fqr334,_fqr339],[2,124955122,573300214,1668540308,181165543,35667484,200,51659046,74270440,10821258,430230728,(-193518612),300950952,901525965,107557682,191473754,107557682,103619414]⟩,⟨[_fqr330,_fqr2,_fqr3,_fqr21,_fqr22,_fqr5,_fqr13,_fqr7,_fqr8,_fqr64,_fqr87,_fqr333,_fqr117,_fqr14,_fqr144,_fqr102,_fqr340,_fqr334],[10,2866501070,5094627016,2544092672,3266109954,178337420,1000,258295230,371352200,2133118210,624775610,(-4590903920),4399101698,224175509,313612901,6163555888,518097070,1349807041]⟩,⟨[_fqr330,_fqr1,_fqr85,_fqr3,_fqr155,_fqr13,_fqr7,_fqr8,_fqr344,_fqr345,_fqr16,_fqr346,_fqr343,_fqr162,_fqr115,_fqr163,_fqr164,_fqr62],[8,499820488,430230728,1027869760,6731502996,800,206636184,297081760,635711388,635711388,3937854868,3437086466,(-4072797854),800362449,414477656,5730287322,6141261784,5119483704]⟩]
private theorem _fqk18:FQ.allOk 17 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr117,_fqr14,_fqr118,_fqr119,_fqr120,_fqr121],[60,5345254320,77679321600,8809465188,11289239396,18073857292,17580789720,11245040160,6000,1739031720,2500174980,12689304920,30797680584,12213369504,3652055100,1062466260,7690790553,7690790553,1093097820]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr117,_fqr124,_fqr125,_fqr119,_fqr126,_fqr127],[60,5345254320,77679321600,8809465188,11289239396,18073857292,17580789720,11245040160,6000,1739031720,2500174980,12689304920,30797680584,12213369504,3652055100,1062466260,7690790553,7690790553,1093097820]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr117,_fqr124,_fqr129,_fqr119,_fqr130,_fqr127],[60,5345254320,77679321600,8809465188,11289239396,18073857292,17580789720,11245040160,6000,1739031720,2500174980,12689304920,30797680584,12213369504,3652055100,1062466260,7690790553,7690790553,1093097820]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr16,_fqr117,_fqr130,_fqr124,_fqr129,_fqr119,_fqr127],[60,5345254320,77679321600,8809465188,11289239396,18073857292,17580789720,11245040160,6000,1739031720,2500174980,12689304920,30797680584,12213369504,7690790553,3652055100,1062466260,7690790553,1093097820]⟩,⟨[_fqr84,_fqr1,_fqr2,_fqr3,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr45,_fqr132,_fqr88,_fqr117,_fqr133,_fqr134,_fqr129,_fqr119,_fqr135],[3,267262716,2736966683,1048974596,730411020,879039486,562252008,300,86951586,125008749,789094564,1346245151,1146999397,341419445,182602755,75610152,53123313,182602755,54654891]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr132,_fqr87,_fqr88,_fqr117,_fqr143,_fqr144,_fqr102,_fqr145,_fqr142,_fqr123,_fqr146],[3,3181753383,826581246,879039486,562252008,300,86951586,125008749,951697869,267262716,702212697,97949105,709334030,182602755,535960428,54654891,53123313,291912537,159369939]⟩]
private theorem _fqk19:FQ.allOk 18 _fqc19=true:=by decide +kernel
@[reducible] private noncomputable def _fqc20:List FQ.C:=[⟨[_fqr84,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr87,_fqr117,_fqr14,_fqr133,_fqr102,_fqr137,_fqr138,_fqr119,_fqr139],[60,77679321600,8809465188,11289239396,18073857292,17580789720,11245040160,6000,1739031720,2500174980,12689304920,5345254320,12213369504,1334858967,2317196133,36142934904,1093097820,1062466260,4503391773,3187398780]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr132,_fqr87,_fqr88,_fqr117,_fqr133,_fqr102,_fqr137,_fqr138,_fqr119,_fqr140],[1,1251745057,107399620,244122388,293013162,187417336,100,28983862,41669583,145094328,99591131,89087572,42910303,162388607,60867585,567870192,18218297,17707771,97304179,53123313]⟩,⟨[_fqr84,_fqr2,_fqr3,_fqr21,_fqr95,_fqr5,_fqr29,_fqr13,_fqr7,_fqr8,_fqr96,_fqr9,_fqr87,_fqr117,_fqr133,_fqr102,_fqr141,_fqr142,_fqr140,_fqr119],[6,7767932160,588764079,23284444,1597169714,1953556953,929026035,600,173903172,250017498,1138611838,390955962,534525432,1172984721,365205510,3807702408,109309782,106246626,218619564,683945388]⟩]
private theorem _fqk20:FQ.allOk 19 _fqc20=true:=by decide +kernel
end _FQCerts



section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x89q3:MixRules62 .psi 32 ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 uk ezr erz kwz z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.pay.pos h.pay.pole.1 uk ezr erz kwz z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pos ezr erz z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x1)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d1x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d4x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d3x0 vr vw)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.floor av ezr erz z0x0 z0x1 d0x1 d2x1)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ezr erz az z0x0 z0x1 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x1 d1x0 d2x1)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d4x0 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d3x1 d3x5 vr)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d5x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d2x3 d3x0 d3x1 d3x5 vr vw)
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos ezr erz z0x0 z0x1 d0x1 d0x2 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.limit h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x1 d0x2 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d0x2 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut erz z0x0 z0x1 d0x1 d0x2 d2x0 d2x2 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.limit ut ezr z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d0x2 d1x0 d2x3)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pos h.pay.floor av ezr erz z0x0 z0x1 d0x1 d0x2 d2x1)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi av ezr erz az z0x0 z0x1 d0x1 d0x2 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x1 d0x2 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x1 d0x2 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d0x2 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut erz z0x0 z0x1 d0x1 d0x2 d2x0 d2x2 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d0x2 d1x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d0x2 d1x0 d2x3)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 z0x1 d0x1 d1x0 d2x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0)
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d2x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut rb erz z0x0 z0x1 d0x0 d1x1)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pos ut uv uk kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.pay.pos ut uv uk kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pos ut uv uk kz kwz z0x1 d0x0 d0x1)

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 21 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.bi h.so h.cz h.pay.pos h.pay.pole.1 uk cm hg ie z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 22 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 23 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 24 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 25 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 26 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 27 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x2 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 6 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm hg ie gr hw z0x2 d0x0 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 7 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 8 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d2x0 d2x1)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d1x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs g0x0 wax0 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk20 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk20 1 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk20 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av uk cm hs lmu g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk19 5 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv lmu2 g0x0 y2 y d0x0 d1x0)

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 14 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1 d1x0 d2x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0)
     ·rcases step53 r (30) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos uv g0x0 wax0 wax1 d0x1 d2x0 d2x1 d3x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3)
      ·rcases step53 w (42) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0)
       ·rcases step53 k (21) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d4x0 d5x0)
     ·rcases step53 k (21) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 3 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x1 d2x2 d3x0 d4x0)
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x1 d5x0)
        ·rcases step53 r (24) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 0 hg high.eq wax0 d2x2 d3x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 wax2 d0x2 d3x0 d4x1 d5x1 d6x0)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos av lm high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (10) with d5x0|d5x0
        ·rcases step53 p (18) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk8 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d2x1 d3x0 d5x0 d6x0 d7x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 ay d7x0 d8x0)
           ·rcases step53 k (26) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk9 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d2x1 d5x0 d6x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0 d9x0)
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 22 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d7x0)
        ·rcases step53 k (26) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 24 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pos ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d6x0)
         ·rcases step53 T (46) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d6x0 d8x0)
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 un d7x0 d8x0)
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 d4x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0 d6x0 d8x0)
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 27 ζ h.q.hc h.bi h.cz h.pay.pos uv ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d4x2 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 28 ζ h.q.hc h.q.he.1 h.bi h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0)
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 29 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0)
     ·rcases step53 p (79) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 30 ζ h.q.hc h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 4 h.q.hv.2 ie high.eq g0x0 wax0 d1x3 d2x0 d3x0 d4x0 d4x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d2x0 d3x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 0 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x3)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 12 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 13 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 14 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pos ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 16 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 17 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 18 ζ h.q.hL h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 19 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm lm la high.eq high.w2 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost701x93q0:MixRules62 .psi 32 ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pos ezr erz z0x0 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut ez z0x0 d0x1 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d0x1 d1x0 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 d0x1 d1x0 d2x0 d2x2 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 16 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ez erz z0x0 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d0x1 d1x0 d2x0 d2x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d1x0 d2x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x2 d4x0 vr vw)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 18 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ez erz z0x0 d0x1 d1x0 d2x0 d2x2 d2x3 d3x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 d0x1 d2x1)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz av ezr erz z0x0 d0x1 d1x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x1 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d2x0 d2x3)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 25 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d0x1 d2x0 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 26 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d0x1 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 27 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 d0x1 d2x0 d3x0 d4x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d0x1 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ue erz z0x0 d0x1 d2x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz z0x0 d0x1 d2x0 d2x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ue erz z0x0 d0x1 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 d0x1 d2x0 d3x0 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 d0x1 d2x0 d2x2 d2x3)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz hz.hw z0x0 d0x1 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz z0x0 d0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz hz.hw z0x0 d0x1 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 8 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d2x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d0x1 d3x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz z0x0 d0x1 d0x2)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az z0x0 d0x1 d1x0 d2x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz re ut erz z0x0 d0x1 d1x0 d2x0)
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur ezr erz z0x0 d0x1 d2x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut rb ezr erz z0x0 d0x0 d1x1)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur ezr erz z0x0 d1x1 d2x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 d0x1 d0x2)
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 h.q.hv.1 ez kwz d0x0 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitMultiple53 hb0 (by decide) (-3) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 kwz d0x1 d2x0 d3x0 d4x0)
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos d0x1 d1x0 d2x0 d3x0 d4x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay d0x1 d1x0 d2x0 d3x0 d4x0 d5x1 d6x0)
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz d0x1 d1x0 d2x0 d3x0 d4x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez d0x0 d0x1 d3x0 d7x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 d0x0 d0x1 d2x0 d3x0 d5x1 d5x2)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 d0x0 d0x1 d2x0 d3x0 d5x1 d5x2 d5x3)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 d0x0 d0x1 d2x0 d3x0 d5x1 d5x2)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 d0x0 d0x1 d2x0 d3x0 d5x1 d5x2 d5x3)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 d0x0 d0x1 d2x0 d3x0 d5x1 d5x2 d5x3)
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d3x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk d0x0 d0x1 d1x0 d2x0 d3x0 d3x2 d5x1)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz d0x0 d0x1 d1x0 d2x0 d2x5 ve)

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 19 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie d0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x1 d1x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 20 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x2 d1x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 21 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 22 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d1x0 d2x0 d2x1 d3x2)
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 25 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 9 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw d0x0 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 10 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 11 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1)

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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 20 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL wax0 d1x0 d2x1)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL d0x0 d2x0 d2x1)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d1x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 d0x0 d2x0 d2x3)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 d1x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 d0x0 d2x0 d2x3)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av hk hs rv lmu2 g0x0 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av hk hs rv lmu2 g0x0 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av hk hs rv lmu g0x0 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 25 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs hL lmu2 g0x0 y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 18 ζ h.q.hi h.bi h.cz h.pay.pos ut uk ur cm ie hk hs rv lmu2 g0x0 y2 d0x0)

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 19 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 yn ya hg la high.eq wax0 d0x1 d1x0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d3x2)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 d0x1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 d0x1 d2x1 d2x2)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 22 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk12 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x2 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 d0x2 d2x0 d3x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 d0x2 d2x1 d2x2)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 25 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos av hg high.eq high.w2 wax0 wax1 d0x2 d3x1 d4x0)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
         ·rcases step53 p (18) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk8 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d3x1 d4x0 d6x0 d7x0 d8x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 ay d8x0 d9x0)
            ·rcases step53 k (26) with d10x0|d10x0
             ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk9 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d3x1 d6x0 d7x0 d10x0)
             ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x1 d5x0 d6x0 d7x0 d10x0)
          ·rcases step53 k (26) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 27 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 d0x2 d3x1 d4x0 d5x0 d6x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x1 d4x0 d5x0 d6x0 d8x0)
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 29 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pos ie high.eq high.w5 g0x0 wax0 wax1 d0x2 d3x1 d4x0 d5x0 d7x0)
          ·rcases step53 T (46) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 30 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x1 d4x0 d5x0 d7x0 d9x0)
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 un d8x0 d9x0)
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 d5x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d0x2 d1x0 d4x0 d5x0 d7x0 d9x0)
        ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 0 ζ h.q.hc h.bi h.cz h.pay.pos h.pay.floor um lm high.eq g0x0 wax0 wax1 d0x2 d1x0 d3x1 d5x2 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 d0x2 d1x0 d3x1 d6x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 d0x2 d2x0 d2x3 d3x0)
      ·rcases step53 p (79) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 3 ζ h.q.hc h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d2x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d3x0 d4x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 h.q.he.2 h.q.ha hg lm d1x0 d2x1 d3x0)
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 1 h.q.hi high.eq g0x0 d1x0 d2x1 d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 5 ζ h.q.hc h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d4x1 d4x2 d4x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 6 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d3x0 d4x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 7 ζ h.q.hc h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d2x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 7 ζ h.q.hc h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d2x1 d2x3)
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x4 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 d0x2 d1x0 d1x1 d1x5 d2x3)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 5 ie high.w2 d1x0 d1x1 d2x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 5 ie high.w2 d1x0 d1x1 d2x1)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 d0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax0 d0x1 d1x0 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x1 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x1 d1x0 d1x1 d1x3)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 15 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x0 d2x1)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 18 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y2 d0x0 d0x1)
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 19 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos av lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x0 d3x1)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x4)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 20 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 21 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pos ut lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 22 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 22 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 23 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 24 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 25 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk16 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm high.eq high.w2 g0x1 y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
