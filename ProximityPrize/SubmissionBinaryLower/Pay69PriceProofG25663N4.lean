import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 358362232 (.sub (.v 0) (.v 1))) (.mul 250819430 (.v 1))) (.mul (-349537901) (.v 2))) (.mul 114112800 (.v 3))) (.mul 172759064 (.sub (.v 4) (.v 5)))) (.mul (-286855864) (.v 6))) (.mul (-17355980) (.sub (.v 7) (.v 5)))) (.mul 37665050 (.v 8))) (.mul 5835646 (.v 9))) (.mul 14378479 (.v 10))) (.mul 23005404 (.v 11))) (.mul 11664559 (.v 12))) (.mul 11847343 (.v 13))) (.mul 1446332 (.v 14))) (.mul 3834217 (.v 15))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr17:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def _fqr18:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr20:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr22:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr23:FQ.R:=.le (.sub (.mul 2 (.v 5)) (.mul 2 (.v 2))) (.v 6)
private noncomputable def _fqr24:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def _fqr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def _fqr26:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 4)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 2))) (.k 1))
private noncomputable def _fqr27:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr28:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr29:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def _fqr30:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr32:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr34:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def _fqr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def _fqr36:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr37:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def _fqr38:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def _fqr39:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr40:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def _fqr41:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr42:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr43:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr44:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr45:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def _fqr46:FQ.R:=.le (.add (.sub (.v 0) (.mul 2 (.v 1))) (.k 1)) (.v 2)
private noncomputable def _fqr47:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr48:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr49:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def _fqr50:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def _fqr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr52:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr58:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr59:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr60:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.v 16) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr62:FQ.R:=.le (.v 16) (.mul 2 (.v 4))
private noncomputable def _fqr63:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr64:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr66:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr70:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr71:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 2 (.k 256))
private noncomputable def _fqr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def _fqr74:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def _fqr75:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def _fqr76:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr77:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def _fqr78:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr79:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def _fqr81:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 31))
private noncomputable def _fqr82:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr83:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def _fqr84:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr85:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def _fqr86:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def _fqr87:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def _fqr88:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr89:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr90:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr91:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr92:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def _fqr94:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr95:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def _fqr96:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def _fqr97:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def _fqr98:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr99:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr100:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr101:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def _fqr102:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr103:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def _fqr104:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr105:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr107:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr108:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr109:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def _fqr110:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr111:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def _fqr113:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr114:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def _fqr115:FQ.R:=.le (.sub (.v 0) (.k 256)) (.v 1)
private noncomputable def _fqr116:FQ.R:=.le (.mul (-2) (.k 256)) (.v 2)
private noncomputable def _fqr117:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))))) (.v 6)
private noncomputable def _fqr118:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))))) (.v 7)
private noncomputable def _fqr119:FQ.R:=.le (.neg (.k 256)) (.v 8)
private noncomputable def _fqr120:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 358362232 (.sub (.v 9) (.v 10))) (.mul 250819430 (.v 10))) (.mul (-349537901) (.v 11))) (.mul 114112800 (.v 3))) (.mul 172759064 (.sub (.v 4) (.v 12)))) (.mul (-286855864) (.v 13))) (.mul (-17355980) (.sub (.v 5) (.v 12)))) (.mul 37665050 (.v 1))) (.mul 5000 (.v 13))) (.mul 5835646 (.v 14))) (.mul 14378479 (.v 15))) (.mul (-152724508) (.v 0))) (.mul 23005404 (.v 16))) (.mul 11664559 (.v 8))) (.mul 11847343 (.v 2))) (.mul 1446332 (.v 7))) (.mul 3834217 (.v 6))) (.k 0)
private noncomputable def _fqr121:FQ.R:=.le (.add (.v 9) (.v 11)) (.k 1)
private noncomputable def _fqr122:FQ.R:=.le (.sub (.mul 2 (.v 0)) (.v 9)) (.v 4)
private noncomputable def _fqr123:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def _fqr124:FQ.R:=.le (.v 12) (.add (.v 3) (.v 9))
private noncomputable def _fqr125:FQ.R:=.le (.v 10) (.v 9)
private noncomputable def _fqr126:FQ.R:=.le (.mul 2 (.v 12)) (.v 15)
private noncomputable def _fqr127:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr128:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 9))) (.v 17)) (.v 13)) (.v 14)
private noncomputable def _fqr129:FQ.R:=.le (.add (.v 11) (.mul 3 (.v 12))) (.v 17)
private noncomputable def _fqr130:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 358362232 (.sub (.v 0) (.v 1))) (.mul 250819430 (.v 1))) (.mul (-349537901) (.v 2))) (.mul 114112800 (.v 3))) (.mul 172759064 (.sub (.v 4) (.v 5)))) (.mul (-286855864) (.v 6))) (.mul (-17355980) (.sub (.v 7) (.v 5)))) (.mul 37665050 (.v 8))) (.mul 5000 (.v 6))) (.mul 5835646 (.v 9))) (.mul 14378479 (.v 10))) (.mul (-152724508) (.v 11))) (.mul 23005404 (.v 12))) (.mul 11664559 (.v 13))) (.mul 11847343 (.v 14))) (.mul 1446332 (.v 15))) (.mul 3834217 (.v 16))) (.k 0)
private noncomputable def _fqr131:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def _fqr132:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def _fqr133:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr134:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def _fqr135:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr136:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def _fqr137:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def _fqr138:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr139:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def _fqr140:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def _fqr141:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def _fqr142:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def _fqr143:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def _fqr144:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def _fqr145:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def _fqr146:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def _fqr147:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def _fqr148:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def _fqr149:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def _fqr150:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def _fqr151:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr152:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def _fqr153:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr154:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 15)
private noncomputable def _fqr155:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr156:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def _fqr157:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def _fqr158:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def _fqr159:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def _fqr160:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr161:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def _fqr162:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def _fqr163:FQ.R:=.le (.add (.mul 2 (.v 1)) (.v 4)) (.add (.v 2) (.v 3))
private noncomputable def _fqr164:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def _fqr165:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul 2 (.k 128))
private noncomputable def _fqr166:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr167:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr168:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def _fqr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul 2 (.k 256))
private noncomputable def _fqr170:FQ.R:=.le (.add (.mul 2 (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def _fqr171:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr172:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 1)) (.v 3))
private noncomputable def _fqr173:FQ.R:=.le (.v 2) (.k 257)
private noncomputable def _fqr174:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 1)
private noncomputable def _fqr175:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul 2 (.k 128))
private noncomputable def _fqr176:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 256))
private noncomputable def _fqr178:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr179:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def _fqr180:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def _fqr181:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr182:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr183:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr184:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr185:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def _fqr186:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def _fqr187:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr188:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def _fqr189:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def _fqr190:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr191:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def _fqr192:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr193:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def _fqr194:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def _fqr195:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def _fqr196:FQ.R:=.le (.mul 2 (.k 256)) (.v 15)
private noncomputable def _fqr197:FQ.R:=.le (.v 18) (.mul 2 (.k 256))
private noncomputable def _fqr198:FQ.R:=.le (.mul 0 (.k 256)) (.v 16)
private noncomputable def _fqr199:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def _fqr200:FQ.R:=.le (.v 1) (.mul 2 (.k 256))
private noncomputable def _fqr201:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def _fqr202:FQ.R:=.le (.mul 9 (.k 256)) (.v 15)
private noncomputable def _fqr203:FQ.R:=.le (.v 18) (.mul 3 (.k 256))
private noncomputable def _fqr204:FQ.R:=.le (.mul 3 (.k 256)) (.v 16)
private noncomputable def _fqr205:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def _fqr206:FQ.R:=.le (.v 1) (.mul 3 (.k 256))
private noncomputable def _fqr207:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def _fqr208:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def _fqr209:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 256))) (.v 14)
private noncomputable def _fqr210:FQ.R:=.le (.mul 15 (.k 256)) (.v 16)
private noncomputable def _fqr211:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def _fqr212:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def _fqr213:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr214:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr215:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr216:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def _fqr217:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr218:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul 2 (.k 0))
private noncomputable def _fqr219:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr220:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def _fqr221:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def _fqr222:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def _fqr223:FQ.R:=.le (.sub (.v 19) (.k 256)) (.v 13)
private noncomputable def _fqr224:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def _fqr225:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 256))) (.v 14)
private noncomputable def _fqr226:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr227:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def _fqr228:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def _fqr229:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def _fqr230:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def _fqr231:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def _fqr232:FQ.R:=.le (.mul 4 (.v 11)) (.v 19)
private noncomputable def _fqr233:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr234:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def _fqr235:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)
private noncomputable def _fqr236:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def _fqr237:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def _fqr238:FQ.R:=.le (.k 3) (.v 19)
private noncomputable def _fqr239:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 19)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr240:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr241:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr242:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def _fqr243:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr244:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr245:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def _fqr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def _fqr247:FQ.R:=.le (.v 7) (.k 255)
private noncomputable def _fqr248:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 1)
private noncomputable def _fqr249:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul 2 (.k 127))
private noncomputable def _fqr250:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr251:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def _fqr252:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def _fqr253:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul 2 (.k 256))
private noncomputable def _fqr254:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def _fqr255:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def _fqr256:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 6))
private noncomputable def _fqr257:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr258:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def _fqr259:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))
private noncomputable def _fqr260:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def _fqr261:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def _fqr262:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def _fqr263:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.v 2)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr264:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 7))
private noncomputable def _fqr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def _fqr266:FQ.R:=.le (.v 7) (.k 179)
private noncomputable def _fqr267:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def _fqr268:FQ.R:=.le (.v 7) (.k 178)
private noncomputable def _fqr269:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def _fqr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def _fqr271:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def _fqr272:FQ.R:=.le (.v 7) (.k 333)
private noncomputable def _fqr273:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul 5 (.k 256))
private noncomputable def _fqr274:FQ.R:=.le (.v 5) (.k 179)
private noncomputable def _fqr275:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def _fqr276:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def _fqr277:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def _fqr278:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def _fqr279:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr280:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr281:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 5 (.k 256))
private noncomputable def _fqr282:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 4)) (.v 1))
private noncomputable def _fqr283:FQ.R:=.le (.v 3) (.k 180)
private noncomputable def _fqr284:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def _fqr285:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def _fqr286:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr287:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def _fqr288:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def _fqr289:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def _fqr290:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 84))
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def _fqr292:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def _fqr293:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def _fqr294:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr295:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1)))) (.add (.mul 3 (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def _fqr296:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 0))
private noncomputable def _fqr297:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def _fqr298:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def _fqr299:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def _fqr300:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def _fqr301:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr302:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr303:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def _fqr304:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr305:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def _fqr306:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def _fqr307:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def _fqr308:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def _fqr309:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr310:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr311:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr312:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def _fqr313:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr314:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def _fqr315:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr316:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr317:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def _fqr318:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1196884479 (.sub (.v 0) (.v 1))) (.mul 1146399999 (.v 1))) (.mul (-1600541442) (.v 2))) (.mul 329279545 (.v 3))) (.mul 976341998 (.sub (.v 4) (.v 5)))) (.mul (-1305605544) (.v 6))) (.mul (-269169194) (.sub (.v 7) (.v 5)))) (.mul 57932704 (.v 8))) (.mul 29183047 (.v 9))) (.mul 40775735 (.v 10))) (.mul 100 (.v 11))) (.mul 49585736 (.v 12))) (.mul 9682503 (.v 13))) (.mul 38244791 (.v 14))) (.k 0)
private noncomputable def _fqr319:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def _fqr320:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def _fqr321:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def _fqr322:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def _fqr323:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def _fqr324:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def _fqr325:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def _fqr326:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr327:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr328:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr329:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr330:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr331:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def _fqr332:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr333:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def _fqr334:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def _fqr335:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr336:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr337:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr338:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr339:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr340:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def _fqr341:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr342:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr343:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr344:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr345:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr346:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr347:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr348:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def _fqr349:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr350:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def _fqr351:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr352:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def _fqr353:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def _fqr354:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 34))
private noncomputable def _fqr355:FQ.R:=.le (.v 3) (.k 15)
private noncomputable def _fqr356:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def _fqr357:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 3)
private noncomputable def _fqr358:FQ.R:=.le (.mul 4 (.add (.k 34) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr359:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr360:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def _fqr361:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def _fqr362:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def _fqr363:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def _fqr364:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr365:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def _fqr366:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def _fqr367:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr368:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def _fqr369:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def _fqr370:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr371:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def _fqr372:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))))) (.v 4)
private noncomputable def _fqr373:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))))) (.v 5)
private noncomputable def _fqr374:FQ.R:=.le (.sub (.v 0) (.k 64)) (.v 6)
private noncomputable def _fqr375:FQ.R:=.le (.neg (.k 64)) (.v 7)
private noncomputable def _fqr376:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1196884479 (.sub (.v 8) (.v 9))) (.mul 1146399999 (.v 9))) (.mul (-1600541442) (.v 10))) (.mul 329279545 (.v 1))) (.mul 976341998 (.sub (.v 2) (.v 11)))) (.mul (-1305605544) (.v 12))) (.mul (-269169194) (.sub (.v 3) (.v 11)))) (.mul 57932704 (.v 6))) (.mul 2012775348 (.v 12))) (.mul 29183047 (.v 13))) (.mul 40775735 (.v 14))) (.mul (-514948210) (.v 0))) (.mul 100 (.v 15))) (.mul 49585736 (.v 7))) (.mul 9682503 (.v 5))) (.mul 38244791 (.v 4))) (.k 0)
private noncomputable def _fqr377:FQ.R:=.le (.sub (.mul 2 (.v 0)) (.v 8)) (.v 2)
private noncomputable def _fqr378:FQ.R:=.le (.add (.v 8) (.v 10)) (.k 1)
private noncomputable def _fqr379:FQ.R:=.le (.add (.v 8) (.v 10)) (.v 12)
private noncomputable def _fqr380:FQ.R:=.le (.v 11) (.add (.v 1) (.v 8))
private noncomputable def _fqr381:FQ.R:=.le (.add (.v 10) (.v 11)) (.k 1)
private noncomputable def _fqr382:FQ.R:=.le (.v 9) (.v 8)
private noncomputable def _fqr383:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 3))) (.k 34)) (.mul 31 (.v 8))) (.v 16)) (.v 12)) (.v 13)
private noncomputable def _fqr384:FQ.R:=.le (.add (.v 10) (.mul 3 (.v 11))) (.v 16)
private noncomputable def _fqr385:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1196884479 (.sub (.v 0) (.v 1))) (.mul 1146399999 (.v 1))) (.mul (-1600541442) (.v 2))) (.mul 329279545 (.v 3))) (.mul 976341998 (.sub (.v 4) (.v 5)))) (.mul (-1305605544) (.v 6))) (.mul (-269169194) (.sub (.v 7) (.v 5)))) (.mul 57932704 (.v 8))) (.mul 2012775348 (.v 6))) (.mul 29183047 (.v 9))) (.mul 40775735 (.v 10))) (.mul (-514948210) (.v 11))) (.mul 100 (.v 12))) (.mul 49585736 (.v 13))) (.mul 9682503 (.v 14))) (.mul 38244791 (.v 15))) (.k 0)
private noncomputable def _fqr386:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def _fqr387:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def _fqr388:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr389:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def _fqr390:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr391:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr392:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr393:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def _fqr394:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def _fqr395:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def _fqr396:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def _fqr397:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def _fqr398:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def _fqr399:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def _fqr400:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr401:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def _fqr402:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr403:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def _fqr404:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def _fqr405:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr406:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def _fqr407:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr408:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def _fqr409:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr410:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def _fqr411:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr412:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def _fqr413:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def _fqr414:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def _fqr415:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr416:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def _fqr417:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def _fqr418:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def _fqr419:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def _fqr420:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def _fqr421:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def _fqr422:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def _fqr423:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def _fqr424:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def _fqr425:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def _fqr426:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def _fqr427:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def _fqr428:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr429:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def _fqr430:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def _fqr431:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def _fqr432:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr433:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr434:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr435:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr436:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr437:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def _fqr438:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def _fqr439:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr440:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def _fqr441:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def _fqr442:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def _fqr443:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def _fqr444:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr445:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def _fqr446:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def _fqr447:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def _fqr448:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def _fqr449:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def _fqr450:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def _fqr451:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def _fqr452:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr453:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr454:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def _fqr455:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def _fqr456:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def _fqr457:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def _fqr458:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def _fqr459:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def _fqr460:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def _fqr461:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 8))
private noncomputable def _fqr462:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def _fqr463:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 22))
private noncomputable def _fqr464:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def _fqr465:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 1)) (.v 3)) (.v 4))
private noncomputable def _fqr466:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul 5 (.k 64))
private noncomputable def _fqr467:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 22))
private noncomputable def _fqr468:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def _fqr469:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 5)) (.v 2))
private noncomputable def _fqr470:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr471:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr472:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def _fqr473:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr474:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr475:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 5 (.k 64))
private noncomputable def _fqr476:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr477:FQ.R:=.le (.v 8) (.k 46)
private noncomputable def _fqr478:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def _fqr479:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def _fqr480:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def _fqr481:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def _fqr482:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def _fqr483:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr484:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def _fqr485:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def _fqr486:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 23))
private noncomputable def _fqr487:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def _fqr488:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def _fqr489:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr490:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def _fqr491:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def _fqr492:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr493:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def _fqr494:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 0)) (.mul 4 (.v 1))) (.k 34)) (.mul 31 (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def _fqr495:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 6)) (.v 3)) (.v 7))
private noncomputable def _fqr496:FQ.R:=.le (.mul 5 (.v 1)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 2 (.v 4))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr497:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def _fqr498:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul 6 (.k 64))
private noncomputable def _fqr499:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul 2 (.k 21))
private noncomputable def _fqr500:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def _fqr501:FQ.R:=.le (.v 5) (.k 30)
private noncomputable def _fqr502:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def _fqr503:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def _fqr504:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def _fqr505:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def _fqr506:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr507:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 7))) (.v 6)) (.v 3))) (.mul 4 (.v 9))) (.mul 10 (.v 1))) (.mul 48 (.v 2))) (.k 28)) (.v 10)
private noncomputable def _fqr508:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul 2 (.k 21))
private noncomputable def _fqr509:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 1))) (.mul 4 (.k 24))
private noncomputable def _fqr510:FQ.R:=.le (.v 10) (.k 27)
private noncomputable def _fqr511:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def _fqr512:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def _fqr513:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 3))
private noncomputable def _fqr514:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def _fqr515:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul 6 (.k 64))
private noncomputable def _fqr516:FQ.R:=.le (.v 7) (.k 52)
private noncomputable def _fqr517:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 5))
private noncomputable def _fqr518:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def _fqr519:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul 6 (.k 64))
private noncomputable def _fqr520:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 6)) (.mul 4 (.v 2))) (.v 4)) (.v 0))) (.mul 4 (.v 7))) (.mul 10 (.v 1))) (.mul 48 (.v 8))) (.k 28)) (.v 9)
private noncomputable def _fqr521:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr522:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.k 24))
private noncomputable def _fqr523:FQ.R:=.le (.v 9) (.k 30)
private noncomputable def _fqr524:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def _fqr525:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 6)
private noncomputable def _fqr526:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 7))
private noncomputable def _fqr527:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 7)) (.v 4))) (.mul 6 (.k 64))
private noncomputable def _fqr528:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 4))) (.v 6)) (.v 0))) (.mul 4 (.v 9))) (.mul 10 (.v 3))) (.mul 48 (.v 2))) (.k 28)) (.v 10)
private noncomputable def _fqr529:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr530:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 3))) (.mul 4 (.k 24))
private noncomputable def _fqr531:FQ.R:=.le (.v 10) (.k 30)
private noncomputable def _fqr532:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 8)
private noncomputable def _fqr533:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr534:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 9)
private noncomputable def _fqr535:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 24))
private noncomputable def _fqr536:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def _fqr537:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def _fqr538:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr539:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 0)
private noncomputable def _fqr540:FQ.R:=.le (.v 5) (.k 27)
private noncomputable def _fqr541:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def _fqr542:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def _fqr543:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr544:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 4))) (.mul 2 (.v 3))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr545:FQ.R:=.le (.v 10) (.k 48)
private noncomputable def _fqr546:FQ.R:=.le (.v 9) (.k 84)
private noncomputable def _fqr547:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def _fqr548:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def _fqr549:FQ.R:=.le (.v 10) (.k 84)
private noncomputable def _fqr550:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def _fqr551:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr552:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def _fqr553:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def _fqr554:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def _fqr555:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def _fqr556:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def _fqr557:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 5))
private noncomputable def _fqr558:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr559:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def _fqr560:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 1))
private noncomputable def _fqr561:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def _fqr562:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def _fqr563:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 6)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def _fqr564:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def _fqr565:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def _fqr566:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def _fqr567:FQ.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 2))) (.mul 5 (.v 1))) (.k 2))
private noncomputable def _fqr568:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul 6 (.k 64))
private noncomputable def _fqr569:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def _fqr570:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 5)
private noncomputable def _fqr571:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def _fqr572:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 6 (.k 64))
private noncomputable def _fqr573:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr574:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 4)
private noncomputable def _fqr575:FQ.R:=.le (.v 3) (.k 44)
private noncomputable def _fqr576:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr577:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr578:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr579:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def _fqr580:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 6))
private noncomputable def _fqr581:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul 6 (.k 64))
private noncomputable def _fqr582:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def _fqr583:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 7)) (.mul 4 (.v 3))) (.v 5)) (.v 0))) (.mul 15 (.v 0))) (.mul 42 (.v 2))) (.k 31)) (.mul 15 (.v 5))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul 2 (.v 8))
private noncomputable def _fqr584:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr585:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def _fqr586:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr587:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def _fqr588:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def _fqr589:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def _fqr590:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 3)) (.v 5)) (.v 6))
private noncomputable def _fqr591:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.mul 4 (.v 2)))
private noncomputable def _fqr592:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr593:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def _fqr594:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def _fqr595:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr596:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr597:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr598:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr599:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def _fqr600:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def _fqr601:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def _fqr602:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def _fqr603:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr604:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr605:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def _fqr606:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def _fqr607:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def _fqr608:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr609:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def _fqr610:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def _fqr611:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr27,_fqr28],[1,1]⟩,⟨[_fqr28,_fqr27],[1,1]⟩,⟨[_fqr142,_fqr143],[1,1]⟩,⟨[_fqr394,_fqr395],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr28,_fqr82,_fqr83],[2,1,1]⟩,⟨[_fqr160,_fqr174,_fqr175],[1,1,1]⟩,⟨[_fqr114,_fqr193,_fqr194],[4,1,1]⟩,⟨[_fqr114,_fqr193,_fqr200],[4,1,1]⟩,⟨[_fqr114,_fqr193,_fqr206],[4,1,1]⟩,⟨[_fqr160,_fqr82,_fqr218],[1,1,1]⟩,⟨[_fqr160,_fqr248,_fqr249],[1,1,1]⟩,⟨[_fqr371,_fqr193,_fqr416],[4,1,1]⟩,⟨[_fqr371,_fqr193,_fqr422],[4,1,1]⟩,⟨[_fqr371,_fqr193,_fqr427],[4,1,1]⟩,⟨[_fqr2,_fqr537,_fqr538],[2,1,1]⟩,⟨[_fqr2,_fqr543,_fqr302],[2,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr46,_fqr47],[1,1]⟩,⟨[_fqr151,_fqr152],[1,1]⟩,⟨[_fqr177,_fqr178],[1,1]⟩,⟨[_fqr178,_fqr177],[1,1]⟩,⟨[_fqr160,_fqr304,_fqr302,_fqr305],[3,1,1,2]⟩,⟨[_fqr400,_fqr401],[1,1]⟩,⟨[_fqr404,_fqr405],[1,1]⟩,⟨[_fqr405,_fqr404],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr160,_fqr306,_fqr307,_fqr267,_fqr308],[3,2,1,1,2]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr160,_fqr161,_fqr162,_fqr163,_fqr164,_fqr165],[2,2,1,1,1,2]⟩,⟨[_fqr114,_fqr169,_fqr170,_fqr171,_fqr172,_fqr173],[12,1,6,(-6),2,10]⟩,⟨[_fqr114,_fqr280,_fqr281,_fqr104,_fqr282,_fqr283],[12,(-6),1,(-6),2,10]⟩,⟨[_fqr371,_fqr280,_fqr572,_fqr573,_fqr574,_fqr575],[8,(-4),1,4,4,8]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr2,_fqr78,_fqr79,_fqr80,_fqr81],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr250,_fqr273,_fqr274,_fqr275],[14,6,2,2,1,4,6]⟩,⟨[_fqr160,_fqr19,_fqr20,_fqr21,_fqr288,_fqr289,_fqr290],[5,3,3,3,4,1,6]⟩,⟨[_fqr160,_fqr19,_fqr309,_fqr310,_fqr171,_fqr311],[2,1,1,1,(-3),1]⟩,⟨[_fqr160,_fqr464,_fqr465,_fqr466,_fqr467,_fqr468,_fqr469],[10,12,(-6),1,10,(-6),2]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr479,_fqr480,_fqr481,_fqr482],[3,2,3,4,1,1,6]⟩,⟨[_fqr160,_fqr19,_fqr20,_fqr479,_fqr491,_fqr492,_fqr493],[5,3,3,4,1,6,3]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr240,_fqr31,_fqr250,_fqr251,_fqr252,_fqr253,_fqr254],[14,4,2,2,2,6,1,2]⟩,⟨[_fqr2,_fqr561,_fqr479,_fqr562,_fqr563,_fqr564,_fqr565,_fqr566],[3,3,4,3,1,2,3,8]⟩,⟨[_fqr2,_fqr511,_fqr567,_fqr514,_fqr568,_fqr569,_fqr570,_fqr88],[20,20,4,16,(-5),20,4,12]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr479,_fqr576,_fqr577,_fqr578,_fqr579],[3,3,5,6,1,(-1),1,9]⟩,⟨[_fqr160,_fqr589,_fqr479,_fqr590,_fqr591,_fqr584,_fqr104,_fqr311],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr26],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[_fqr2,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr72,_fqr26],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[_fqr2,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr75,_fqr26],[1,51,43,2,2,1,4,1,1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr242,_fqr243,_fqr244,_fqr245],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr242,_fqr243,_fqr244,_fqr246],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr242,_fqr244,_fqr72,_fqr247],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr250,_fqr255,_fqr252,_fqr256,_fqr253,_fqr257],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[_fqr2,_fqr19,_fqr31,_fqr263,_fqr242,_fqr264,_fqr265,_fqr266,_fqr267],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr242,_fqr244,_fqr265,_fqr268],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr295,_fqr296,_fqr297,_fqr298,_fqr299,_fqr92,_fqr267,_fqr300],[12,36,24,(-9),4,4,28,36]⟩,⟨[_fqr2,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr363,_fqr26],[1,51,43,2,2,1,4,1,1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr441,_fqr243,_fqr244,_fqr442],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr441,_fqr243,_fqr244,_fqr443],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr240,_fqr31,_fqr21,_fqr241,_fqr441,_fqr244,_fqr456,_fqr457],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr494,_fqr495,_fqr496,_fqr497,_fqr498,_fqr499,_fqr500,_fqr501,_fqr88],[5,5,11,54,(-10),27,28,5,210]⟩,⟨[_fqr2,_fqr240,_fqr511,_fqr512,_fqr513,_fqr514,_fqr515,_fqr516],[12,8,4,4,12,8,(-3),12]⟩,⟨[_fqr494,_fqr495,_fqr496,_fqr497,_fqr498,_fqr499,_fqr539,_fqr540,_fqr88],[3,3,1,10,1,5,28,3,98]⟩,⟨[_fqr295,_fqr296,_fqr593,_fqr594,_fqr299,_fqr92,_fqr267,_fqr569],[12,36,24,(-9),4,4,28,36]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr160,_fqr19,_fqr20,_fqr21,_fqr22,_fqr441,_fqr461,_fqr462,_fqr463,_fqr257],[10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[_fqr2,_fqr19,_fqr471,_fqr472,_fqr473,_fqr474,_fqr475,_fqr476,_fqr257,_fqr477],[14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[_fqr2,_fqr554,_fqr555,_fqr556,_fqr557,_fqr497,_fqr558,_fqr559,_fqr547,_fqr560],[3,1,3,1,4,4,(-1),2,4,1]⟩,⟨[_fqr160,_fqr19,_fqr20,_fqr580,_fqr514,_fqr581,_fqr582,_fqr583,_fqr584,_fqr585],[20,42,42,25,50,(-10),15,1,5,2]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr160,_fqr19,_fqr517,_fqr518,_fqr519,_fqr520,_fqr521,_fqr522,_fqr523,_fqr524,_fqr525],[20,8,20,40,15,4,40,16,4,192,220]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr2,_fqr19,_fqr502,_fqr503,_fqr504,_fqr505,_fqr506,_fqr507,_fqr508,_fqr487,_fqr509,_fqr510],[21,6,21,55,180,140,(-30),3,49,19,12,3]⟩,⟨[_fqr160,_fqr306,_fqr21,_fqr526,_fqr505,_fqr527,_fqr528,_fqr529,_fqr530,_fqr531,_fqr308,_fqr532],[20,192,8,20,40,15,4,40,16,4,192,220]⟩,⟨[_fqr2,_fqr19,_fqr502,_fqr503,_fqr504,_fqr544,_fqr505,_fqr506,_fqr507,_fqr545,_fqr546,_fqr547],[292,80,292,92,316,80,584,(-139),8,8,32,236]⟩]
private theorem _fqk10:FQ.allOk 11 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr318,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr111,_fqr12,_fqr13,_fqr14,_fqr15],[1,57932704,42600438,50484480,100,29183047,40775735,201805983,505334823,201821982,598448739,15999,(-329263546),49585736,9682503,38244791]⟩,⟨[_fqr318,_fqr1,_fqr2,_fqr3,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr111,_fqr12,_fqr13,_fqr14,_fqr319,_fqr320],[1,57932704,42600438,50484480,29183047,40775735,201805983,505334823,201821982,598448739,15999,(-329263546),49585736,9682503,100,38244791]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr110,_fqr98,_fqr44,_fqr108,_fqr111,_fqr366,_fqr367,_fqr368],[6,347596224,297514416,6878304000,302906880,600,175098282,244654410,698562176,3055165828,7833633264,535526606,4243036824,1290227943,58095018,229468746]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr2,_fqr3,_fqr6,_fqr48,_fqr110,_fqr98,_fqr44,_fqr108,_fqr111,_fqr366,_fqr367,_fqr319,_fqr320],[6,347596224,297514416,6878304000,302906880,175098282,244654410,698562176,3055165828,7833633264,535526606,4243036824,1290227943,58095018,600,229468746]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr110,_fqr98,_fqr44,_fqr108,_fqr111,_fqr367,_fqr369,_fqr370],[6,347596224,297514416,6878304000,302906880,600,175098282,244654410,698562176,3055165828,7833633264,535526606,4243036824,58095018,1060759197,229468746]⟩]
private theorem _fqk11:FQ.allOk 15 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15,_fqr16],[2,75330100,14511473,215069604,16000,46010808,11671292,28756958,86632341,224205827,86616341,262889560,(-228193600),23329118,23694686,2892664,7668434]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15,_fqr17,_fqr18],[2,75330100,14511473,215069604,16000,11671292,28756958,86632341,224205827,86616341,262889560,(-228193600),23329118,23694686,2892664,46010808,7668434]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr2,_fqr84,_fqr3,_fqr5,_fqr6,_fqr85,_fqr86,_fqr87,_fqr40,_fqr88,_fqr89,_fqr90,_fqr91,_fqr92],[1,37665050,11664559,250803430,16000,107542802,23005404,5835646,1446332,(-32863196),11847343,3834217,349537901,286855864,126646126,14378479,131452780]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr31,_fqr19,_fqr4,_fqr5,_fqr6,_fqr44,_fqr93,_fqr85,_fqr87,_fqr40,_fqr90,_fqr91,_fqr94],[1,37665050,11664559,214910300,296151391,35893130,143435932,23005404,5835646,71945564,38850770,1446332,11847343,3834217,126646126,14378479,298839016]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr2,_fqr84,_fqr3,_fqr5,_fqr6,_fqr7,_fqr85,_fqr86,_fqr87,_fqr40,_fqr88,_fqr89,_fqr90,_fqr92],[1,37665050,11664559,250803430,16000,107542802,23005404,5835646,14378479,1446332,(-32863196),11847343,3834217,349537901,286855864,155403084,131452780]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr31,_fqr19,_fqr4,_fqr5,_fqr6,_fqr7,_fqr44,_fqr93,_fqr85,_fqr87,_fqr40,_fqr90,_fqr94],[1,37665050,11664559,214910300,296151391,35893130,143435932,23005404,5835646,14378479,71945564,38850770,1446332,11847343,3834217,155403084,298839016]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr2,_fqr3,_fqr5,_fqr6,_fqr102,_fqr98,_fqr85,_fqr86,_fqr87,_fqr40,_fqr88,_fqr89,_fqr103],[1,37665050,11664559,131452780,119350650,107542802,23005404,5835646,23934304,131468780,1446332,(-1),11847343,3834217,349537901,155403084,14378479]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr93,_fqr85,_fqr87,_fqr40,_fqr104,_fqr105,_fqr90,_fqr106,_fqr107],[1,37665050,11664559,250819430,107542802,23005404,5835646,14378479,38850770,1446332,11847343,3834217,349537901,143435932,155403084,286855864,298839016]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr108,_fqr93,_fqr85,_fqr87,_fqr40,_fqr104,_fqr90,_fqr106,_fqr109],[1,37665050,11664559,119350650,107542802,23005404,5835646,14378479,131468780,38850770,1446332,11847343,3834217,(-68802743),155403084,286855864,155403084]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr2,_fqr3,_fqr6,_fqr48,_fqr110,_fqr98,_fqr44,_fqr108,_fqr111,_fqr93,_fqr85,_fqr17,_fqr18],[3,112995150,34993677,35542029,752410290,322628406,17506938,43135437,53036729,326901649,860567592,67504691,466209252,116552310,4338996,69016212,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr110,_fqr98,_fqr44,_fqr108,_fqr111,_fqr85,_fqr112,_fqr113],[3,112995150,34993677,35542029,752410290,322628406,69016212,17506938,43135437,53036729,326901649,860567592,67504691,466209252,4338996,116552310,11502651]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr3,_fqr5,_fqr6,_fqr48,_fqr44,_fqr11,_fqr322,_fqr323,_fqr324,_fqr325,_fqr49,_fqr326],[4,231730816,198342944,71354230572,85297392408,201937920,400,116732188,1414345608,58625056104,16537251036,1414345608,(-3157970761),38730012,152979164,1251242668,1414345608]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr42,_fqr31,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr44,_fqr10,_fqr323,_fqr324,_fqr325,_fqr328,_fqr329],[3,173798112,148757208,141467689,73836384,151453440,300,3108583332,122327205,370535592,2383406706,1246027002,(-1425372388),29047509,114734373,29183047,3546329037]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr330,_fqr331],[4,231730816,198342944,965168890,5648926332,1426892788,1661369336,201937920,400,1414345608,5895760596,(-912940485),38730012,152979164,1251242668,58366094,583660940]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr332],[4,231730816,198342944,5602196848,6232587272,494047456,201937920,400,583660940,1414345608,2010553728,5895760596,(-912940485),38730012,152979164,1251242668,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr333],[4,231730816,198342944,1383944792,843231848,583724936,201937920,400,1750982820,163102940,1661241344,2244966280,1226473076,(-912940485),38730012,152979164,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr334,_fqr335],[4,231730816,198342944,1840660300,3897943512,2010553728,785877926,201937920,400,1414345608,4144777776,(-912940485),38730012,152979164,1251242668,875491410,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr336],[12,695192448,595028832,852693380,8191864896,6031661184,4984108008,605813760,1200,1167321880,4243036824,10683350508,(-2738821455),116190036,458937492,3753728004,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr337],[24,1390384896,1190057664,4040030520,21053017312,12063322368,9968216016,1211627520,2400,1167321880,8486073648,23701344776,(-5477642910),232380072,917874984,7507456008,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr2,_fqr33,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr338,_fqr60,_fqr331],[4,231730816,198342944,907750972,4356047048,201937920,400,163102940,1120528400,1974609808,1226473076,(-912940485),38730012,152979164,58366094,1729508822,1750982820]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr332],[4,231730816,198342944,3591643120,6232587272,2010553728,494047456,201937920,400,583660940,1414345608,5895760596,(-912940485),38730012,152979164,1251242668,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr60,_fqr333,_fqr339],[100,5793270400,4958573600,36610735040,55187341560,5048448000,10000,28244631660,35358640200,61721704580,(-22823512125),968250300,3824479100,31281066700,25064279320,682655408,776496942]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr338,_fqr60,_fqr335],[4,231730816,198342944,2146960692,1426892788,2245030276,201937920,400,1414345608,3561116836,(-912940485),38730012,152979164,1251242668,29183047,56237755,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr42,_fqr2,_fqr31,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr338,_fqr340],[4,231730816,198342944,875427414,907750972,1708162816,201937920,400,163102940,2828691216,2828691216,1226473076,(-912940485),38730012,152979164,58366094,1750982820]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr334,_fqr341],[4,231730816,198342944,3897943512,1224739798,785877926,201937920,400,1414345608,785813930,4144777776,(-912940485),38730012,152979164,1251242668,875491410,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr343,_fqr331],[80,4634616320,3966858880,12973534895,5961567540,90303098240,4038758400,8000,28286912160,75108428280,(-18258809700),774600240,3059583280,25024853360,356723197,810598683,36643842590]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr66,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr88,_fqr333],[4,231730816,198342944,843231848,583724936,201937920,400,1750982820,2244966280,1414345608,1226473076,(-912940485),38730012,152979164,1251242668,3105987768,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr335],[44,2549038976,2181772384,10616857790,37624430172,20365108188,18275062696,2221317120,4400,15557801688,43841572716,(-10042345335),426030132,1682770804,13763669348,175098282,466928752]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr88,_fqr344,_fqr331],[80,4634616320,3966858880,70852685815,4038758400,8000,35662386085,28286912160,42684480960,(-18258809700),774600240,3059583280,25024853360,356723197,42674353440,810598683,36643842590]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr339],[4,231730816,198342944,89677480,2730621632,2010553728,1661369336,201937920,400,583660940,1414345608,3561116836,(-912940485),38730012,152979164,1251242668,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr345],[44,2549038976,2181772384,10616857790,37624430172,20365108188,18275062696,2221317120,4400,15557801688,43841572716,(-10042345335),426030132,1682770804,13763669348,175098282,466928752]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr88,_fqr346,_fqr331],[500,28966352000,24792868000,433710051160,25242240000,50000,227956154800,176793201000,250566032340,(-114117560625),4841251500,19122395500,156405333500,2432169652,299138656320,810598683,226997519480]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr342,_fqr88,_fqr347,_fqr331],[1040,60250012160,51569165440,917031922180,52503859200,104000,451452038860,367729858080,554898252480,(-237364526100),10069803120,39774582640,325323093680,5448000244,554766594720,810598683,468263966840]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr2,_fqr3,_fqr5,_fqr7,_fqr324,_fqr323,_fqr325,_fqr342,_fqr107,_fqr104,_fqr348,_fqr90,_fqr106,_fqr349],[4,231730816,198342944,2134224048,201937920,400,163102940,38730012,(-912940485),152979164,58366094,1108170684,6402165768,4669287520,2828691216,4930591706,9891773692]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr2,_fqr33,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr10,_fqr323,_fqr324,_fqr325,_fqr350,_fqr343],[4,231730816,198342944,1480626348,3885206868,2605064228,201937920,400,583660940,163102940,4740796432,3784743824,(-912940485),38730012,152979164,5895760596,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr33,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr9,_fqr10,_fqr323,_fqr324,_fqr325,_fqr350,_fqr344],[4,231730816,198342944,1280206636,470840180,201937920,400,583660940,163102940,5124037660,1550563108,3201082884,(-912940485),38730012,152979164,3561116836,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr2,_fqr33,_fqr16,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr323,_fqr324,_fqr325,_fqr350,_fqr345],[4,231730816,198342944,896965408,2134224048,854081408,1750982820,201937920,400,163102940,3573474552,3201082884,(-912940485),38730012,152979164,5895760596,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr33,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr9,_fqr10,_fqr323,_fqr324,_fqr325,_fqr350,_fqr346],[12,695192448,595028832,4424280848,1412520540,605813760,1200,1167321880,489308820,15372112980,4651689324,9603248652,(-2738821455),116190036,458937492,10683350508,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr33,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr9,_fqr10,_fqr323,_fqr324,_fqr325,_fqr350,_fqr347],[24,1390384896,1190057664,11183205456,2825041080,1211627520,2400,1167321880,978617640,33078869720,11638022408,19206497304,(-5477642910),232380072,917874984,23701344776,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr33,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr343,_fqr331],[60,3475962240,2975144160,2589619385,74421951470,3029068800,6000,20775347970,439836150,52764089240,(-13694107275),580950180,2294687460,18328803870,356723197,518768213,30158305920]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr339],[4,231730816,198342944,2100231208,2730621632,1661369336,201937920,400,583660940,1414345608,2010553728,3561116836,(-912940485),38730012,152979164,1251242668,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr335],[20,1158654080,991714720,15316358795,19489717560,8306846680,1009689600,2000,7071728040,10052768640,20723888880,(-4564702425),193650060,764895820,6256213340,87549141,204281329]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr336],[12,695192448,595028832,6884354564,8191864896,4984108008,605813760,1200,1167321880,4243036824,6031661184,10683350508,(-2738821455),116190036,458937492,3753728004,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr337],[24,1390384896,1190057664,16103352888,21053017312,9968216016,1211627520,2400,1167321880,8486073648,12063322368,23701344776,(-5477642910),232380072,917874984,7507456008,29183047]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr344,_fqr331],[60,3475962240,2975144160,56260842335,3029068800,6000,12973427005,5212301580,16002882540,32013360720,(-13694107275),580950180,2294687460,2765757480,356723197,518768213,30158305920]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr333,_fqr339],[4,231730816,198342944,2506427932,1965714988,1706208076,201937920,400,628499680,1414345608,3471439356,(-912940485),38730012,152979164,1251242668,2241937,56124157]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr335],[20,1158654080,991714720,5263590155,19489717560,10052768640,8306846680,1009689600,2000,7071728040,20723888880,(-4564702425),193650060,764895820,6256213340,87549141,204281329]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr345],[20,1158654080,991714720,15316358795,19489717560,8306846680,1009689600,2000,7071728040,10052768640,20723888880,(-4564702425),193650060,764895820,6256213340,87549141,204281329]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr346,_fqr331],[380,22014427520,18842579680,351995599680,19184102400,38000,76112741880,22635879080,111726953680,192375920300,(-86729346075),3679351140,14533020580,7141099780,2432169652,518768213,191002604160]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr49,_fqr351,_fqr347,_fqr331],[800,46346163200,39668588800,753603019220,40387584000,80000,169520571980,69497354400,213371767200,426844809600,(-182588097000),7746002400,30595832800,36876766400,5448000244,518768213,402110745600]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr352,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr353,_fqr354,_fqr355],[4,231730816,198342944,5809002854,15077023352,235028386,201937920,400,583660940,259019070,10188745020,(-1694356121),38730012,152979164,116732188,303825812,791018784]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr3,_fqr5,_fqr356,_fqr8,_fqr9,_fqr10,_fqr11,_fqr322,_fqr323,_fqr324,_fqr325,_fqr353,_fqr357],[4,231730816,198342944,1573110550,201937920,400,75956453,1162159165,954948889,1314072071,2673566088,279835128,(-259304764),38730012,152979164,40775735,2518580148]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr16,_fqr3,_fqr5,_fqr356,_fqr8,_fqr10,_fqr11,_fqr323,_fqr324,_fqr325,_fqr358],[4,231730816,198342944,6636893252,2827679044,1050653688,116732188,201937920,400,116732188,119732216,1311108776,3794581212,(-562743921),38730012,152979164,163102940]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr3,_fqr356,_fqr352,_fqr359,_fqr44,_fqr10,_fqr11,_fqr323,_fqr324,_fqr319,_fqr320],[48,2780769792,2380115328,42652108853,91714653920,8699420661,2423255040,1156131846,1156131846,81551470,40945574948,15727258347,47492209824,(-7079132932),464760144,4800,1835749968]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr33,_fqr3,_fqr5,_fqr327,_fqr48,_fqr359,_fqr44,_fqr10,_fqr360,_fqr361,_fqr49,_fqr362,_fqr329],[6,347596224,297514416,1598492387,569948183,302906880,600,7092658074,2300591975,58366094,9261002650,171123001,(-2850744776),58095018,3456723821,229468746,7092658074]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr3,_fqr5,_fqr327,_fqr48,_fqr10,_fqr11,_fqr360,_fqr361,_fqr49,_fqr362,_fqr330],[4,231730816,198342944,1459216346,7220682184,2010553728,201937920,400,583660940,920298152,494047456,5895760596,(-912940485),38730012,757195212,152979164,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr42,_fqr31,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr360,_fqr361,_fqr362,_fqr338],[4,231730816,198342944,32195566,2551394664,201937920,400,1750982820,163102940,2828691216,843231848,2828691216,1226473076,(-912940485),38730012,152979164,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr360,_fqr361,_fqr49,_fqr362,_fqr334,_fqr341],[4,231730816,198342944,3897943512,1224739798,785877926,201937920,400,1414345608,785813930,4144777776,(-912940485),38730012,1251242668,152979164,875491410,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr42,_fqr2,_fqr3,_fqr5,_fqr327,_fqr48,_fqr359,_fqr44,_fqr10,_fqr360,_fqr361,_fqr49,_fqr362,_fqr342],[100,5793270400,4958573600,589241785,29862260632,5048448000,10000,94568774320,473430904,184695114,88067384240,35993379980,(-21900036555),968250300,828540140,3824479100,1182109679]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr42,_fqr2,_fqr3,_fqr5,_fqr327,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr360,_fqr361,_fqr362,_fqr351],[4,231730816,198342944,248946470,950570976,201937920,400,4085626580,163102940,494047456,2961124704,1661369336,59151196,(-912940485),38730012,152979164,58366094]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr356,_fqr352,_fqr10,_fqr11,_fqr360,_fqr361,_fqr353,_fqr362],[4,231730816,198342944,1599943685,8526362085,1563631259,918636463,201937920,400,75956453,279835128,790714241,5751816492,(-888949801),38730012,40775735,152979164]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr33,_fqr16,_fqr3,_fqr5,_fqr356,_fqr44,_fqr10,_fqr11,_fqr364,_fqr365,_fqr353,_fqr362],[4,231730816,198342944,3583327636,9086032341,498883771,279835128,201937920,400,75956453,1563631259,1210466933,5751816492,888949801,38730012,40775735,152979164]⟩,⟨[_fqr318,_fqr1,_fqr321,_fqr53,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr352,_fqr44,_fqr10,_fqr11,_fqr364,_fqr365,_fqr328,_fqr362],[12,695192448,595028832,11868462572,25164012192,605813760,1200,354888594,134420226,1750982820,11284609644,1482142368,14185316148,2155160515,116190036,116732188,458937492]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr387,_fqr319,_fqr190,_fqr388,_fqr134,_fqr135,_fqr389],[4,198342944,1595799308,595993732,797931652,400,116732188,524926084,163102940,1977559252,231730816,5425183712,1232879908,38730012,3626622868,46503755,152979164]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr385,_fqr386,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr387,_fqr319,_fqr190,_fqr323,_fqr393,_fqr389,_fqr134],[4,198342944,1595799308,595993732,797931652,400,116732188,524926084,163102940,1977559252,231730816,5425183712,1232879908,69686281,38730012,152979164,3626622868]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr190,_fqr323,_fqr393,_fqr396,_fqr134,_fqr145,_fqr389],[4,198342944,1595799308,595993732,797931652,400,116732188,524926084,163102940,1977559252,1232879908,69686281,38730012,5425183712,3626622868,(-231730816),152979164]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr190,_fqr323,_fqr393,_fqr134,_fqr397,_fqr147,_fqr389],[12,595028832,4787397924,1787981196,2393794956,1200,350196564,1574778252,489308820,5932677756,3698639724,209058843,116190036,10879868604,(-16043820320),231730816,458937492]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr190,_fqr323,_fqr393,_fqr134,_fqr398,_fqr399,_fqr389],[4,198342944,1595799308,595993732,797931652,400,116732188,524926084,163102940,1977559252,1232879908,69686281,38730012,3626622868,5193452896,231730816,152979164]⟩,⟨[_fqr385,_fqr53,_fqr2,_fqr19,_fqr13,_fqr6,_fqr48,_fqr110,_fqr387,_fqr319,_fqr190,_fqr155,_fqr180,_fqr402,_fqr403,_fqr14,_fqr389],[8,3842484958,7799256872,793021638,800,233464376,326205880,5004970672,463461632,3198155862,3011770952,1196897478,6854279910,292490423,77460024,396685888,305958328]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr98,_fqr215,_fqr213,_fqr233,_fqr425,_fqr431,_fqr423,_fqr430],[6,347596224,4243018824,2231279898,302906880,600,175098282,167402295,77252115,1975677270,1056427662,538338388,3724947550,3089689260,297514416,58095018,229468746]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr190,_fqr425,_fqr447,_fqr362,_fqr413,_fqr449,_fqr90,_fqr450],[4,231730816,198342944,6581469624,2336801124,2538739044,400,116732188,163102940,2828679216,2059792840,(-365515567),38730012,152979164,5367430260,2828691216,5222422176]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr425,_fqr447,_fqr362,_fqr413,_fqr449,_fqr90,_fqr88,_fqr451],[2,115865408,99171472,1414339608,2292799998,100968960,200,58366094,81551470,1029896420,134584597,19365006,76489582,1414345608,1414345608,3201082884,1196897478]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr190,_fqr425,_fqr458,_fqr320,_fqr420,_fqr470,_fqr90],[4,231730816,198342944,3244862924,5604182120,595993732,797931652,400,116732188,163102940,3210439160,2059792840,69686281,38730012,152979164,3626622868,2828691216]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr110,_fqr425,_fqr458,_fqr320,_fqr420,_fqr99,_fqr166,_fqr478],[4,231730816,198342944,2828679216,2393742960,595993732,797931652,400,116732188,3210439160,2059792840,69686281,38730012,152979164,381747944,163102940,3626622868]⟩]
private theorem _fqk14:FQ.allOk 16 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr34,_fqr10,_fqr11,_fqr35,_fqr36,_fqr37,_fqr38,_fqr39,_fqr40],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,(-275825800),5785328,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr34,_fqr10,_fqr11,_fqr35,_fqr36,_fqr37,_fqr38,_fqr39,_fqr17,_fqr18],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,8964105,238913773,827653183,80856500,506786937,(-275825800),5785328,14378479,92021616,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr10,_fqr11,_fqr35,_fqr36,_fqr37,_fqr38,_fqr41,_fqr39,_fqr40],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,(-287777940),5785328,2988035,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr10,_fqr11,_fqr35,_fqr36,_fqr37,_fqr38,_fqr41,_fqr39,_fqr17,_fqr18],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,238913773,821677113,116712920,512763007,(-287777940),5785328,2988035,14378479,92021616,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr37,_fqr38,_fqr41,_fqr45,_fqr40],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,(-330077335),4338996,5835646,744545100,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr37,_fqr38,_fqr41,_fqr45,_fqr17,_fqr18],[3,112995150,34993677,35542029,73915531,19066761,322628406,657010410,43135437,116070492,466333959,291139872,(-330077335),4338996,5835646,744545100,69016212,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr50,_fqr51,_fqr40,_fqr52],[4,150660200,46658236,47389372,491990618,675663857,430171208,92021616,310806168,54565930,1034501066,(-230825720),5785328,253292252,95825787,11671292,15336868,308364494]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr54],[1,37665050,11664559,11847343,165573446,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,(-57706430),1446332,63323063,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr10,_fqr11,_fqr36,_fqr37,_fqr38,_fqr40,_fqr55],[1,37665050,11664559,11847343,139837053,90732606,107542802,23005404,29178230,14378479,38690164,97046624,102274550,87550690,(-57706430),1446332,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr50,_fqr40,_fqr56],[1,37665050,11664559,11847343,78038756,179201645,90732606,53279279,107542802,23005404,77701542,219003470,(-57706430),1446332,63323063,43767345,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr57],[6,225990300,69987354,71084058,1380856,725071110,544395636,582279744,645256812,138032424,116712920,466209252,1138951440,(-346238580),8677992,379938378,23005302,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr58],[12,451980600,139974708,142168116,236187552,1916993900,1088791272,1164559488,1290513624,276064848,116712920,932418504,2511328720,(-692477160),17355984,759876756,46010604,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr43,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr51,_fqr17,_fqr18],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,29178230,77701542,306538160,(-57706430),1446332,63323063,2917823,23005404,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr2,_fqr33,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr37,_fqr38,_fqr59,_fqr40,_fqr60,_fqr52],[2,75330100,23329118,23694686,110317088,457631667,215085604,46010808,28756958,95820354,203313261,146224640,(-115412860),2892664,5835646,7668434,194995597,175069380]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr32,_fqr3,_fqr5,_fqr43,_fqr48,_fqr10,_fqr11,_fqr36,_fqr37,_fqr38,_fqr49,_fqr40,_fqr54],[2,75330100,23329118,23694686,35232327,181465212,215085604,46010808,58356460,78022756,77380328,239781427,373294893,(-115412860),2892664,49265798,7668434,5835646]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr10,_fqr11,_fqr37,_fqr38,_fqr40,_fqr60,_fqr61],[2,75330100,23329118,23694686,64752292,139869053,215085604,46010808,175069380,28756958,31068062,170937115,146224640,(-115412860),2892664,7668434,81480593,5835646]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr59,_fqr40,_fqr60,_fqr56],[2,75330100,23329118,23694686,183333910,123108752,252449708,215085604,46010808,155403084,379650480,(-115412860),2892664,126646126,2917823,7668434,33580983,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr31,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr37,_fqr38,_fqr59,_fqr40,_fqr62],[1,37665050,11664559,11847343,43751345,55158544,107492907,107542802,23005404,14378479,155403084,155403084,73112320,(-57706430),1446332,2917823,3834217,87534690]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr31,_fqr3,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr37,_fqr38,_fqr59,_fqr17,_fqr18],[1,37665050,11664559,11847343,11375199,139869053,107542802,87534690,14378479,155403084,32376146,155403084,73112320,(-57706430),1446332,2917823,23005404,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr50,_fqr63,_fqr40],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,(-57706430),1446332,63323063,43767345,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr50,_fqr63,_fqr17,_fqr18],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,77701542,53263279,219003470,(-57706430),1446332,63323063,43767345,2917823,23005404,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr65,_fqr52],[10,376650500,116645590,118473430,386175455,359074250,2201553760,1075428020,230054040,777015420,2142065960,(-577064300),14463320,633230630,7694297,38342170,21483933,830383090]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr54],[1,37665050,11664559,11847343,256306052,295914565,38690164,107542802,23005404,29178230,77701542,90732606,306538160,(-57706430),1446332,63323063,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr55],[1,37665050,11664559,11847343,81236672,120845185,97046624,107542802,23005404,29178230,77701542,90732606,189825240,(-57706430),1446332,63323063,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr56],[11,414315550,128310149,130320773,1287509497,1708614025,1067512864,1182970822,253059444,854716962,910523976,2321503480,(-634770730),15909652,696553693,8753469,42176387,23342584]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr57],[6,225990300,69987354,71084058,545776492,725071110,582279744,645256812,138032424,116712920,466209252,544395636,1138951440,(-346238580),8677992,379938378,23005302,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr58],[12,451980600,139974708,142168116,1324978824,1916993900,1164559488,1290513624,276064848,116712920,932418504,1088791272,2511328720,(-692477160),17355984,759876756,46010604,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr67,_fqr52],[10,376650500,116645590,118473430,1728371895,1075428020,230054040,437879660,312034555,464980865,1282708640,(-577064300),14463320,168249765,7694297,38342170,21483933,830383090]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr55],[1,37665050,11664559,11847343,120845185,81236672,97046624,107542802,23005404,29178230,77701542,9495934,189825240,(-57706430),1446332,63323063,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr56],[11,414315550,128310149,130320773,376985521,1708614025,910523976,1067512864,1182970822,253059444,854716962,2321503480,(-634770730),15909652,696553693,8753469,42176387,23342584]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr68],[11,414315550,128310149,130320773,376985521,1708614025,910523976,1067512864,1182970822,253059444,854716962,2321503480,(-634770730),15909652,696553693,8753469,42176387,23342584]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr69,_fqr52],[250,9416262500,2916139750,2961835750,42242520390,26885700500,5751351000,9765375185,6082149235,13343236265,30349001360,(-14426607500),361583000,2487529485,213841358,958554250,85935732,20544737920]⟩]
private theorem _fqk15:FQ.allOk 17 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr64,_fqr40,_fqr70,_fqr52],[130,4896456500,1516392670,1540154590,22361414970,13980564260,2990702520,5370176585,4056449215,6044751245,16675212320,(-7501835900),188023160,2187246945,121509794,498448210,21483933,10580140840]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr37,_fqr38,_fqr41,_fqr64,_fqr17,_fqr18],[3,112995150,34993677,35542029,61506446,242430291,322628406,582555900,43135437,116070492,466333959,291139872,(-168759230),4338996,872012,7445451,69016212,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr65,_fqr52],[15,564975750,174968385,177710145,252255560,307782465,3610102520,1613142030,345081060,1165523130,3059213000,(-865596450),21694980,949845945,15388594,57513255,28378751,1360989090]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr66,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr40,_fqr55],[1,37665050,11664559,11847343,120845185,90732606,87550690,107542802,23005404,29178230,9495934,77701542,189825240,(-57706430),1446332,63323063,3834217,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr56],[10,376650500,116645590,118473430,1293807515,1792016450,970466240,1075428020,230054040,777015420,907326060,2190034700,(-577064300),14463320,633230630,8753469,38342170,20424761]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr67,_fqr52],[30,1129951500,349936770,355420290,5454416080,3226284060,690162120,1505996405,936103665,1394942595,3848125920,(-1731192900),43389960,504749295,30777188,115026510,56757502,2721978180]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr56],[10,376650500,116645590,118473430,386481455,1792016450,907326060,970466240,1075428020,230054040,777015420,2190034700,(-577064300),14463320,633230630,8753469,38342170,20424761]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr68],[10,376650500,116645590,118473430,386481455,1792016450,907326060,970466240,1075428020,230054040,777015420,2190034700,(-577064300),14463320,633230630,8753469,38342170,20424761]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr69,_fqr52],[190,7156359500,2216266210,2250995170,34071655990,20433132380,4371026760,8875806375,4793506505,9969786475,23236314120,(-10964221700),274803080,2061595495,213841358,728501230,56757502,17239195140]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr33,_fqr3,_fqr5,_fqr66,_fqr48,_fqr10,_fqr11,_fqr37,_fqr38,_fqr49,_fqr71,_fqr40,_fqr70,_fqr52],[200,7533010000,2332911800,2369468600,36551965540,21508560400,4601080800,9850784360,6240691100,9299617300,25654172800,(-11541286000),289266400,3364995300,243019588,766843400,28378751,18146521200]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr37,_fqr38,_fqr71,_fqr17,_fqr18],[1,37665050,11664559,11847343,34531332,35200327,107542802,204247610,14378479,38690164,125932933,97046624,14755860,(-57706430),1446332,2917823,23005404,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr34,_fqr10,_fqr11,_fqr35,_fqr36,_fqr73,_fqr74,_fqr39,_fqr18],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,(-275825800),5785328,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr10,_fqr11,_fqr35,_fqr36,_fqr73,_fqr74,_fqr41,_fqr39,_fqr18],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,(-287777940),5785328,2988035,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr73,_fqr74,_fqr41,_fqr45,_fqr18],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,(-330077335),4338996,5835646,744545100,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr11,_fqr73,_fqr74,_fqr49,_fqr51,_fqr18],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,(-57706430),1446332,63323063,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr31,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr73,_fqr74,_fqr59,_fqr18],[1,37665050,11664559,11847343,11375199,139869053,107542802,23005404,87534690,14378479,155403084,32376146,155403084,73112320,(-57706430),1446332,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr73,_fqr74,_fqr49,_fqr50,_fqr63,_fqr18],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,(-57706430),1446332,63323063,43767345,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr73,_fqr74,_fqr41,_fqr64,_fqr18],[3,112995150,34993677,35542029,61506446,242430291,322628406,69016212,582555900,43135437,116070492,466333959,291139872,(-168759230),4338996,872012,7445451,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr73,_fqr74,_fqr71,_fqr18],[1,37665050,11664559,11847343,34531332,35200327,107542802,23005404,204247610,14378479,38690164,125932933,97046624,14755860,(-57706430),1446332,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr34,_fqr10,_fqr11,_fqr35,_fqr36,_fqr76,_fqr77,_fqr39,_fqr18],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,275825800,5785328,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr10,_fqr11,_fqr35,_fqr36,_fqr76,_fqr77,_fqr41,_fqr39,_fqr18],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,287777940,5785328,2988035,14378479,15336868]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr76,_fqr77,_fqr41,_fqr45,_fqr18],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,330077335,4338996,5835646,744545100,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr53,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr43,_fqr48,_fqr11,_fqr76,_fqr77,_fqr49,_fqr51,_fqr18],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,57706430,1446332,63323063,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr31,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr76,_fqr77,_fqr59,_fqr18],[1,37665050,11664559,11847343,11375199,139869053,107542802,23005404,87534690,14378479,155403084,32376146,155403084,73112320,57706430,1446332,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr31,_fqr32,_fqr33,_fqr3,_fqr5,_fqr48,_fqr44,_fqr11,_fqr76,_fqr77,_fqr49,_fqr50,_fqr63,_fqr18],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,57706430,1446332,63323063,43767345,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr76,_fqr77,_fqr41,_fqr64,_fqr18],[3,112995150,34993677,35542029,61506446,242430291,322628406,69016212,582555900,43135437,116070492,466333959,291139872,168759230,4338996,872012,7445451,11502651]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr30,_fqr42,_fqr2,_fqr3,_fqr5,_fqr43,_fqr7,_fqr8,_fqr44,_fqr10,_fqr11,_fqr76,_fqr77,_fqr71,_fqr18],[1,37665050,11664559,11847343,34531332,35200327,107542802,23005404,204247610,14378479,38690164,125932933,97046624,14755860,57706430,1446332,2917823,3834217]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr3,_fqr4,_fqr5,_fqr7,_fqr34,_fqr44,_fqr93,_fqr85,_fqr87,_fqr40,_fqr88,_fqr90,_fqr97,_fqr50],[6,225990300,69987354,1322964188,253935040,391321772,138032424,86270874,35013876,363157120,546532751,8677992,71084058,23005302,168783198,932418504,2472411172,1253712524]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr2,_fqr3,_fqr4,_fqr5,_fqr7,_fqr93,_fqr85,_fqr87,_fqr40,_fqr88,_fqr90,_fqr97,_fqr50,_fqr59],[6,225990300,69987354,1633600494,127037144,323962792,321294020,138032424,86270874,546532751,8677992,71084058,23005302,812051326,932418504,3032633188,1253712524,17506938]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr2,_fqr3,_fqr4,_fqr5,_fqr7,_fqr93,_fqr85,_fqr87,_fqr40,_fqr88,_fqr90,_fqr97,_fqr50,_fqr64],[1,37665050,11664559,272266749,1720704,44267722,63275080,23005404,14378479,108109426,1446332,11847343,3834217,96437581,155403084,554069248,160321704,2917823]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr3,_fqr4,_fqr5,_fqr7,_fqr44,_fqr93,_fqr85,_fqr87,_fqr40,_fqr88,_fqr90,_fqr97,_fqr50,_fqr71],[6,225990300,69987354,1527211798,207249872,438006940,138032424,86270874,106388696,663245671,8677992,71084058,23005302,238810950,932418504,3266059028,1020286684,17506938]⟩,⟨[_fqr0,_fqr1,_fqr29,_fqr42,_fqr2,_fqr3,_fqr5,_fqr98,_fqr93,_fqr85,_fqr87,_fqr40,_fqr88,_fqr89,_fqr99,_fqr100,_fqr39,_fqr101],[1,37665050,11664559,218987470,49322898,107542802,23005404,481607540,29178229,1446332,11847343,3834217,349537901,38690164,384560916,29178230,5835646,8964105]⟩]
private theorem _fqk16:FQ.allOk 17 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr132,_fqr17,_fqr133,_fqr134,_fqr135,_fqr136],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,4338996,597678032,32867198,11502651]⟩,⟨[_fqr130,_fqr87,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr132,_fqr17,_fqr37,_fqr141,_fqr134,_fqr15,_fqr136],[3,34993677,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,(-19850210),4338996,597678032,35542029,11502651]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr37,_fqr141,_fqr134,_fqr144,_fqr145,_fqr136],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,(-19850210),4338996,597678032,850177690,(-112995150),11502651]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr37,_fqr141,_fqr134,_fqr146,_fqr147,_fqr136],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,(-19850210),4338996,597678032,(-812512640),37665050,11502651]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr37,_fqr141,_fqr134,_fqr148,_fqr149,_fqr136],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,(-19850210),4338996,597678032,737182540,112995150,11502651]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr132,_fqr17,_fqr153,_fqr154,_fqr14,_fqr136,_fqr134],[3,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,32867198,4338996,34993677,11502651,597678032]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr155,_fqr156,_fqr153,_fqr154,_fqr14,_fqr136,_fqr157,_fqr90,_fqr158],[1,37665050,11847343,104291003,5914424,95466672,23005404,5835646,14378479,17990554,268860310,32861946,1446332,11664559,3834217,152724508,155403084,226893452]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr156,_fqr153,_fqr154,_fqr14,_fqr136,_fqr88,_fqr157,_fqr90,_fqr159],[1,37665050,11847343,131447780,250819430,107542802,23005404,5835646,14378479,155403084,1,1446332,11664559,3834217,349537901,152724508,155403084,131468780]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr102,_fqr153,_fqr154,_fqr14,_fqr136,_fqr88,_fqr157,_fqr166,_fqr167],[3,112995150,35542029,262874560,489520730,191159626,131468780,69016212,17506938,466209252,32867198,4338996,34993677,11502651,522738583,458173524,43135437,597678032]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr153,_fqr154,_fqr14,_fqr136,_fqr104,_fqr90,_fqr157,_fqr167],[3,112995150,35542029,262874560,489520730,191159626,131468780,69016212,17506938,43135437,32867198,4338996,34993677,11502651,522738583,466209252,458173524,597678032]⟩,⟨[_fqr130,_fqr1,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr66,_fqr9,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr210,_fqr88,_fqr92],[1,37665050,95395346,107532302,10500,23005404,5835646,14378479,131447780,155403084,(-114091800),152724508,11664559,11847343,1446332,3834217,349495901,131437280]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr213,_fqr157,_fqr211,_fqr212,_fqr202,_fqr210,_fqr94,_fqr90,_fqr28],[1,37665050,286850864,224205827,50486402,57056400,23005404,5835646,14378479,86379532,152724508,11664559,11847343,1446332,3834217,298839016,155403084,122431966]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr66,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr210,_fqr88,_fqr90,_fqr214],[3,112995150,262874560,191159626,131468780,69016212,17506938,43135437,597678032,(-79400840),458173524,34993677,35542029,4338996,11502651,522738583,466209252,489520730]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr210,_fqr104,_fqr90,_fqr219],[3,112995150,262874560,489520730,191159626,131468780,69016212,17506938,43135437,(-79400840),458173524,34993677,35542029,4338996,11502651,522738583,466209252,597678032]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr32,_fqr3,_fqr13,_fqr6,_fqr7,_fqr157,_fqr15,_fqr269,_fqr270,_fqr189,_fqr90,_fqr214,_fqr271,_fqr272],[1,37665050,11664559,286850864,349537901,107542802,23005404,5835646,14378479,152724508,11847343,1446332,(-28528200),3834217,155403084,600357331,286871864,131468780]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr157,_fqr270,_fqr15,_fqr269,_fqr189,_fqr90,_fqr276,_fqr88,_fqr166],[3,112995150,34993677,860552592,489520730,191159626,131468780,69016212,17506938,458173524,(-19850210),35542029,4338996,11502651,466209252,597678032,522738583,43135437]⟩,⟨[_fqr371,_fqr372,_fqr373,_fqr374,_fqr375,_fqr376,_fqr377,_fqr1,_fqr378,_fqr379,_fqr380,_fqr381,_fqr382,_fqr15,_fqr14,_fqr16,_fqr383,_fqr384],[1914660180,76489582,19365006,115865408,99171472,2,1414345596,2665191591,1569295185,1414339611,1196897514,217448085,100968960,81551470,58366091,200,3,3]⟩,⟨[_fqr385,_fqr386,_fqr2,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr387,_fqr319,_fqr190,_fqr138,_fqr388,_fqr391,_fqr392],[20,991714720,15232242276,23477560356,6606591528,7616281128,2000,583660940,815514700,18496149732,10879868604,1158654080,12619427088,14143396080,815896839,193650060,10879868604,764895820]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr387,_fqr319,_fqr138,_fqr388,_fqr391,_fqr389],[20,991714720,14143396080,1088846196,3168781032,6165383244,6606591528,7616281128,2000,583660940,815514700,4714485360,1158654080,12619427088,1580792659,193650060,10879868604,764895820]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr387,_fqr319,_fqr323,_fqr393,_fqr389,_fqr391],[20,991714720,14143396080,1088846196,3168781032,6165383244,6606591528,7616281128,2000,583660940,815514700,4714485360,1158654080,12619427088,2161742839,193650060,764895820,10879868604]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr323,_fqr393,_fqr396,_fqr391,_fqr145,_fqr389],[20,991714720,14143396080,1088846196,3168781032,6165383244,6606591528,7616281128,2000,583660940,815514700,4714485360,2161742839,193650060,12619427088,10879868604,(-1158654080),764895820]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr323,_fqr393,_fqr391,_fqr397,_fqr147,_fqr389],[60,2975144160,42430188240,3266538588,9506343096,18496149732,19819774584,22848843384,6000,1750982820,2446544100,14143456080,6485228517,580950180,32639605812,(-36699627184),1158654080,2294687460]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr323,_fqr393,_fqr391,_fqr398,_fqr399,_fqr389],[20,991714720,14143396080,1088846196,3168781032,6165383244,6606591528,7616281128,2000,583660940,815514700,4714485360,2161742839,193650060,10879868604,11460773008,1158654080,764895820]⟩,⟨[_fqr385,_fqr386,_fqr2,_fqr32,_fqr3,_fqr13,_fqr7,_fqr34,_fqr110,_fqr390,_fqr387,_fqr190,_fqr180,_fqr406,_fqr181,_fqr403,_fqr364,_fqr389],[4,198342944,4773841096,327827084,201937920,400,163102940,116732188,2478494652,116732188,231730816,3479111844,1828062024,533700440,3794581212,38730012,678933957,152979164]⟩,⟨[_fqr385,_fqr386,_fqr2,_fqr32,_fqr3,_fqr13,_fqr7,_fqr34,_fqr110,_fqr390,_fqr387,_fqr190,_fqr180,_fqr406,_fqr181,_fqr407,_fqr408,_fqr389],[4,198342944,4773841096,327827084,201937920,400,163102940,116732188,2478494652,116732188,231730816,3479111844,1828062024,533700440,3794581212,562743921,38730012,152979164]⟩,⟨[_fqr385,_fqr386,_fqr2,_fqr32,_fqr3,_fqr13,_fqr7,_fqr34,_fqr110,_fqr390,_fqr387,_fqr190,_fqr180,_fqr406,_fqr181,_fqr409,_fqr393,_fqr389],[4,198342944,4773841096,327827084,201937920,400,163102940,116732188,2478494652,116732188,231730816,3479111844,1828062024,533700440,3794581212,562743921,38730012,152979164]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr319,_fqr190,_fqr213,_fqr14,_fqr414,_fqr410,_fqr415,_fqr413],[2,115865408,797899654,228310585,329279545,200,58366094,262463042,81551470,988779626,2596726448,616439954,69686281,99171472,906655717,19365006,906655717,76489582]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr319,_fqr190,_fqr213,_fqr14,_fqr410,_fqr415,_fqr414,_fqr413],[2,115865408,797899654,228310585,329279545,200,58366094,262463042,81551470,988779626,2596726448,616439954,69686281,99171472,19365006,906655717,906655717,76489582]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr319,_fqr190,_fqr213,_fqr421,_fqr417,_fqr418,_fqr415,_fqr420],[2,115865408,797899654,228310585,329279545,200,58366094,262463042,81551470,988779626,2596726448,616439954,69686281,906655717,99171472,19365006,906655717,76489582]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr319,_fqr190,_fqr213,_fqr417,_fqr418,_fqr415,_fqr421,_fqr420],[2,115865408,797899654,228310585,329279545,200,58366094,262463042,81551470,988779626,2596726448,616439954,69686281,99171472,19365006,906655717,906655717,76489582]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr190,_fqr213,_fqr425,_fqr417,_fqr423,_fqr415,_fqr426,_fqr420],[2,115865408,797899654,228310585,329279545,200,58366094,262463042,81551470,988779626,616439954,69686281,1029896420,99171472,19365006,906655717,906655717,76489582]⟩,⟨[_fqr385,_fqr1,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr319,_fqr190,_fqr444,_fqr445,_fqr360,_fqr14,_fqr446,_fqr389],[4,231730816,9265184754,2336801124,2538739044,400,116732188,163102940,5222454174,2683715130,3307637420,2828679216,2538707046,(-2683715130),940089977,198342944,38730012,152979164]⟩]
private theorem _fqk17:FQ.allOk 17 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr385,_fqr1,_fqr386,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr319,_fqr190,_fqr445,_fqr447,_fqr362,_fqr413,_fqr448],[4,231730816,198342944,11803891800,2336801124,2538739044,400,116732188,163102940,12838575312,5222422176,8385051512,2828679216,(-5222422176),940089977,38730012,152979164,5077414092]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr319,_fqr190,_fqr445,_fqr447,_fqr362,_fqr413,_fqr90,_fqr104,_fqr452],[20,1158654080,991714720,15232242276,6606591528,7616281128,2000,583660940,815514700,11460773008,14143396080,(-10879868604),2161742839,193650060,764895820,14143456080,(-12597691752),(-10879868604)]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr102,_fqr110,_fqr319,_fqr445,_fqr447,_fqr362,_fqr413,_fqr166,_fqr100],[20,1158654080,991714720,14143396080,1088846196,6606591528,7616281128,2000,583660940,12597751752,1545704328,11460773008,(-10879868604),2161742839,193650060,764895820,815514700,10879868604]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr319,_fqr453,_fqr445,_fqr454,_fqr14,_fqr325,_fqr455],[20,1158654080,15232242276,8245318080,7695437724,6527434932,2000,583660940,815514700,15229611144,9791022408,11460773008,1088846196,(-10879868604),2161742839,991714720,193650060,764895820]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr319,_fqr453,_fqr445,_fqr458,_fqr320,_fqr420,_fqr459,_fqr460,_fqr88,_fqr90],[4,231730816,198342944,2191822372,17332,400,116732188,163102940,333950120,1196871480,(-1196871480),269164861,38730012,152979164,4025550696,5657387764,1614610520,2828691216]⟩,⟨[_fqr385,_fqr1,_fqr2,_fqr3,_fqr13,_fqr445,_fqr425,_fqr14,_fqr408,_fqr483,_fqr484,_fqr39,_fqr485,_fqr486,_fqr487,_fqr88,_fqr90,_fqr488],[4,231730816,10188745020,201937920,400,9397726236,20855245312,198342944,38730012,(-1496601425),152979164,116732188,3412340156,303825812,22701840084,6402165768,2269020960,8814065296]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr489,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr485,_fqr486,_fqr487,_fqr88,_fqr90,_fqr490],[4,231730816,201937920,400,3396248340,9397726236,7270251952,(-1496601425),198342944,38730012,152979164,116732188,6808588496,303825812,5720598384,6402165768,2269020960,1374679724]⟩,⟨[_fqr385,_fqr1,_fqr13,_fqr34,_fqr489,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr485,_fqr533,_fqr487,_fqr88,_fqr90,_fqr302,_fqr28],[12,695192448,1200,350196564,3677849024,11383743636,14235469696,(-1688231763),595028832,116190036,458937492,12514083236,489308820,20299763756,19206497304,7507456008,605813760,7527026808]⟩,⟨[_fqr385,_fqr1,_fqr13,_fqr190,_fqr489,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr533,_fqr487,_fqr88,_fqr90,_fqr534,_fqr302,_fqr214],[4,231730816,400,3626610868,797931652,2393794956,3655656144,(-329279545),198342944,38730012,152979164,163102940,2828691216,2775554900,2502485336,116732188,201937920,6020353828]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr485,_fqr487,_fqr88,_fqr90,_fqr535,_fqr308,_fqr536],[4,231730816,10390682940,400,583660940,3227114720,706914899,198342944,38730012,152979164,116732188,3412340156,5073709492,6402165768,2269020960,303825812,10188745020,8814065296]⟩,⟨[_fqr385,_fqr1,_fqr13,_fqr34,_fqr190,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr487,_fqr88,_fqr90,_fqr536,_fqr302,_fqr214],[4,231730816,400,75956453,3108514344,279835128,2619463096,479045540,198342944,38730012,152979164,40775735,2269020960,3293651424,2420933866,5471981364,201937920,7498637497]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr34,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr485,_fqr487,_fqr88,_fqr90,_fqr536,_fqr308],[4,231730816,4390123153,400,75956453,279835128,2619463096,479045540,198342944,38730012,152979164,40775735,3108514344,5377535304,6402165768,2420933866,5471981364,4188185233]⟩,⟨[_fqr385,_fqr1,_fqr13,_fqr34,_fqr489,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr485,_fqr487,_fqr88,_fqr90,_fqr541,_fqr302,_fqr28],[12,695192448,1200,350196564,3677849024,11383743636,14235469696,(-1688231763),595028832,116190036,458937492,12514083236,20299763756,19206497304,8486073648,489308820,605813760,7527026808]⟩,⟨[_fqr385,_fqr1,_fqr13,_fqr190,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr487,_fqr88,_fqr90,_fqr536,_fqr542,_fqr302,_fqr214],[16,926923264,1600,12130231564,815514700,9870200760,1688312801,793371776,154920048,611916656,163102940,9683735464,13478431508,9683735464,18545841524,303825812,807751680,39109324348]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr485,_fqr487,_fqr88,_fqr90,_fqr536,_fqr542,_fqr308],[16,926923264,26979092784,1600,815514700,9870200760,1688312801,793371776,154920048,611916656,163102940,12130231564,21813967028,25608663072,9683735464,18545841524,303825812,26171341104]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr34,_fqr190,_fqr445,_fqr315,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr90,_fqr548,_fqr549,_fqr550],[1015,58801694560,51241747200,101500,152454702033,1624549563630,468466600938,219152805816,2336216858290,145710626411,50329522040,9827740545,38818462865,63202379781,85756598250,186036289109,211422148099,4664794051323]⟩,⟨[_fqr385,_fqr1,_fqr31,_fqr3,_fqr13,_fqr34,_fqr190,_fqr445,_fqr315,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr551,_fqr90,_fqr552],[32,1853846528,106591602732,1615503360,3200,607651624,157808928876,2238681024,38262882148,174007233360,(-43996238365),1586743552,309840096,1223833312,326205880,56415049828,19367470928,147538559828]⟩,⟨[_fqr385,_fqr1,_fqr42,_fqr3,_fqr13,_fqr34,_fqr190,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr551,_fqr90,_fqr548,_fqr550],[496,28734621184,169415581540,25040302080,49600,51780004176,793868555232,77060959876,409536231912,91172699963,24594525056,4802521488,18969416336,5056191140,196635791032,300195799384,42361404004,1144501133180]⟩,⟨[_fqr385,_fqr1,_fqr31,_fqr3,_fqr13,_fqr190,_fqr445,_fqr315,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr551,_fqr90,_fqr553,_fqr552],[32,1853846528,136366532308,1615503360,3200,187583858452,1631029400,47985308132,211681634048,(-56605009563),1586743552,309840096,1223833312,326205880,67352779060,19367470928,607651624,202834857612]⟩,⟨[_fqr385,_fqr1,_fqr2,_fqr3,_fqr13,_fqr34,_fqr190,_fqr445,_fqr286,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr551,_fqr90,_fqr550],[4,231730816,8882633561,201937920,400,75956453,5035991816,279835128,341543488,2619463096,393659668,198342944,38730012,152979164,40775735,1927477472,2420933866,5130437876]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr34,_fqr110,_fqr190,_fqr445,_fqr315,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr99,_fqr460,_fqr571],[20,1158654080,1009689600,2000,379782265,25591848185,6418980655,1399175640,5471981364,34985240936,(-4444749005),991714720,193650060,764895820,203878675,13487178855,16817086164,20067553793]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr3,_fqr13,_fqr34,_fqr110,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr39,_fqr99,_fqr550,_fqr460],[4,231730816,3108514344,4188185233,201937920,400,75956453,6402165768,279835128,2619463096,479045540,198342944,38730012,152979164,40775735,3981231902,5471981364,2269020960]⟩,⟨[_fqr385,_fqr1,_fqr3,_fqr13,_fqr48,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr49,_fqr586,_fqr485,_fqr487,_fqr88,_fqr587,_fqr552],[4,231730816,201937920,400,1414345608,2292799998,6645392836,(-877230805),198342944,38730012,152979164,1251242668,2292799998,7414279212,12535770426,4109365770,116732188,2191805040]⟩,⟨[_fqr385,_fqr1,_fqr2,_fqr127,_fqr3,_fqr13,_fqr48,_fqr425,_fqr14,_fqr408,_fqr483,_fqr484,_fqr49,_fqr588,_fqr485,_fqr487,_fqr88,_fqr550],[2,115865408,1067112024,291830470,100968960,200,707172804,1029896420,99171472,19365006,134584597,76489582,625621334,29183047,1414339608,1661363336,3201082884,2364219358]⟩,⟨[_fqr385,_fqr1,_fqr2,_fqr3,_fqr13,_fqr48,_fqr190,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr49,_fqr592,_fqr586,_fqr588,_fqr551],[4,231730816,7102301904,201937920,400,1414345608,5924136464,2656049828,7371892496,(-912940485),198342944,38730012,152979164,1251242668,1594359584,478029304,58366094,3733758224]⟩,⟨[_fqr385,_fqr1,_fqr2,_fqr127,_fqr13,_fqr48,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr49,_fqr595,_fqr596,_fqr88,_fqr302,_fqr550],[4,231730816,5164841184,123514864,400,1414345608,(-954193532),151405776,861302479,198342944,38730012,152979164,1251242668,247017728,58366094,7816505376,201937920,7096971856]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr445,_fqr425,_fqr483,_fqr14,_fqr408,_fqr484,_fqr49,_fqr597,_fqr598],[12,695192448,9607072424,10801242456,605813760,1200,4243036824,30007739760,12136803968,33177286716,23986736080,(-4489804275),595028832,116190036,458937492,3753728004,4984108008,350196564]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr127,_fqr3,_fqr13,_fqr34,_fqr390,_fqr190,_fqr489,_fqr445,_fqr286,_fqr425,_fqr409,_fqr599,_fqr39,_fqr389,_fqr485],[336,19465388544,16660807296,93515538168,16962785280,33600,6380342052,67786148248,269140561420,190244772427,432938781617,50213803711,277921072086,74671783284,3253321008,3425161740,12850249776,182219415903]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr3,_fqr13,_fqr34,_fqr190,_fqr489,_fqr445,_fqr425,_fqr409,_fqr599,_fqr39,_fqr389,_fqr551,_fqr90],[4,231730816,198342944,799363324,5118369637,201937920,400,75956453,6402165768,1823993788,5751816492,6267450672,888949801,38730012,40775735,152979164,2269020960,2420933866]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr31,_fqr3,_fqr13,_fqr34,_fqr102,_fqr190,_fqr445,_fqr315,_fqr425,_fqr409,_fqr599,_fqr39,_fqr389,_fqr551,_fqr600],[32,1853846528,1586743552,106591602732,1615503360,3200,607651624,19367470928,157808928876,2238681024,38262882148,174007233360,43996238365,309840096,326205880,1223833312,56415049828,147538559828]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr3,_fqr13,_fqr34,_fqr110,_fqr445,_fqr425,_fqr601,_fqr599,_fqr39,_fqr389,_fqr99,_fqr100,_fqr602],[4,231730816,198342944,3108514344,4188185233,201937920,400,75956453,6402165768,(-854675352),350442136,762673160,38730012,40775735,152979164,3981231902,1134510480,6606491844]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr445,_fqr286,_fqr425,_fqr409,_fqr599,_fqr49,_fqr592,_fqr588,_fqr389],[12,695192448,595028832,4937784904,11728412792,605813760,1200,4243036824,1064844304,4234391260,7467516448,14648161040,2738821455,116190036,3753728004,2483408440,175098282,458937492]⟩]
private theorem _fqk18:FQ.allOk 17 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr385,_fqr1,_fqr386,_fqr2,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr286,_fqr315,_fqr425,_fqr409,_fqr599,_fqr49,_fqr603,_fqr596,_fqr389],[12,695192448,595028832,1063065950,605813760,1200,4243036824,6349220506,583660940,4182998938,2700856570,14648161040,2738821455,116190036,3753728004,372753314,175098282,458937492]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr445,_fqr425,_fqr409,_fqr599,_fqr49,_fqr597,_fqr598,_fqr389],[12,695192448,595028832,9607072424,10801242456,605813760,1200,4243036824,30007739760,12136803968,33177286716,23986736080,4489804275,116190036,3753728004,4984108008,350196564,458937492]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr2,_fqr3,_fqr13,_fqr34,_fqr390,_fqr190,_fqr489,_fqr445,_fqr286,_fqr425,_fqr393,_fqr604,_fqr39,_fqr389],[12,695192448,595028832,6024654456,2652460587,605813760,1200,227869359,2420933866,8924782846,5623894270,15290254328,1965195148,14264310096,116190036,2666849403,122327205,458937492]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr445,_fqr286,_fqr425,_fqr393,_fqr604,_fqr49,_fqr592,_fqr588,_fqr389],[12,695192448,595028832,4937784904,11728412792,605813760,1200,4243036824,1064844304,4234391260,7467516448,14648161040,116190036,2738821455,3753728004,2483408440,175098282,458937492]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr2,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr286,_fqr315,_fqr425,_fqr393,_fqr604,_fqr49,_fqr603,_fqr596,_fqr389],[12,695192448,595028832,1063065950,605813760,1200,4243036824,6349220506,583660940,4182998938,2700856570,14648161040,116190036,2738821455,3753728004,372753314,175098282,458937492]⟩,⟨[_fqr385,_fqr1,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr445,_fqr425,_fqr393,_fqr604,_fqr49,_fqr597,_fqr598,_fqr389],[12,695192448,595028832,9607072424,10801242456,605813760,1200,4243036824,30007739760,12136803968,33177286716,23986736080,116190036,4489804275,3753728004,4984108008,350196564,458937492]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr453,_fqr445,_fqr605,_fqr145,_fqr325,_fqr455,_fqr606],[20,991714720,15232242276,8245318080,7695437724,6527434932,2000,583660940,815514700,15229611144,9791022408,1088846196,(-10879868604),(-12619427088),(-1158654080),193650060,764895820,2161742839]⟩,⟨[_fqr385,_fqr53,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr453,_fqr445,_fqr605,_fqr145,_fqr325,_fqr455,_fqr607,_fqr14],[20,15232242276,8245318080,7695437724,6527434932,2000,583660940,815514700,15229611144,9791022408,1088846196,(-10879868604),(-12619427088),(-1158654080),193650060,764895820,2161742839,991714720]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr3,_fqr13,_fqr34,_fqr390,_fqr190,_fqr489,_fqr445,_fqr286,_fqr605,_fqr145,_fqr325,_fqr455,_fqr608,_fqr39],[12,595028832,6024654456,2652460587,605813760,1200,227869359,2420933866,8924782846,5623894270,15290254328,1965195148,13569117648,(-695192448),116190036,458937492,2666849403,122327205]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr445,_fqr286,_fqr605,_fqr145,_fqr325,_fqr455,_fqr608,_fqr49,_fqr592,_fqr588],[12,595028832,4937784904,11728412792,605813760,1200,4243036824,1064844304,4234391260,7467516448,13952968592,(-695192448),116190036,458937492,2738821455,3753728004,2483408440,175098282]⟩,⟨[_fqr385,_fqr386,_fqr2,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr286,_fqr315,_fqr605,_fqr145,_fqr325,_fqr455,_fqr608,_fqr49,_fqr603,_fqr596],[12,595028832,1063065950,605813760,1200,4243036824,6349220506,583660940,4182998938,2700856570,13952968592,(-695192448),116190036,458937492,2738821455,3753728004,372753314,175098282]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr489,_fqr445,_fqr605,_fqr145,_fqr325,_fqr455,_fqr608,_fqr49,_fqr597,_fqr598],[12,595028832,9607072424,10801242456,605813760,1200,4243036824,30007739760,12136803968,33177286716,23291543632,(-695192448),116190036,458937492,4489804275,3753728004,4984108008,350196564]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr453,_fqr445,_fqr397,_fqr147,_fqr325,_fqr455,_fqr609],[60,2975144160,45696726828,24735954240,23086313172,19582304796,6000,1750982820,2446544100,45688833432,29373067224,3266538588,(-32639605812),(-36699627184),1158654080,580950180,2294687460,6485228517]⟩,⟨[_fqr385,_fqr53,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr489,_fqr445,_fqr286,_fqr397,_fqr147,_fqr325,_fqr455,_fqr610,_fqr14],[24,20071984800,8705075328,54132786,1265760306,2400,700393128,978617640,5657382432,3099909504,3642346080,6923142738,6316887920,463461632,232380072,917874984,(-1342797117),1190057664]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr3,_fqr13,_fqr7,_fqr34,_fqr8,_fqr390,_fqr190,_fqr489,_fqr445,_fqr286,_fqr397,_fqr147,_fqr325,_fqr455,_fqr611],[12,595028832,1786015828,605813760,1200,489308820,350196564,1548459024,3344844224,11477684792,4427466408,10287751564,1095992072,8581554384,231730816,116190036,458937492,1688231763]⟩,⟨[_fqr385,_fqr386,_fqr53,_fqr2,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr387,_fqr453,_fqr445,_fqr286,_fqr399,_fqr325,_fqr455],[6,297514416,4363239526,1935827428,4409422852,805152457,867617933,600,175098282,244654410,1414345608,20556640,120220702,(-1534566310),2161742839,327039584,58095018,229468746]⟩]
private theorem _fqk19:FQ.allOk 17 _fqc19=true:=by decide +kernel
@[reducible] private noncomputable def _fqc20:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr29,_fqr31,_fqr19,_fqr4,_fqr5,_fqr6,_fqr7,_fqr95,_fqr44,_fqr85,_fqr87,_fqr40,_fqr89,_fqr90,_fqr45,_fqr96,_fqr94],[1,37665050,11664559,435001571,55728870,163271672,23005404,5835646,14378479,195074560,131452784,1446332,11847343,3834217,155403080,155403084,195074560,195074560,553420796]⟩,⟨[_fqr114,_fqr115,_fqr116,_fqr117,_fqr118,_fqr119,_fqr120,_fqr121,_fqr6,_fqr122,_fqr123,_fqr124,_fqr125,_fqr126,_fqr127,_fqr15,_fqr16,_fqr128,_fqr129],[391493404,75330100,23694686,7668434,2892664,23329118,2,699075800,626970854,310806160,573701726,262937584,215085604,23934289,46010808,11671290,4822669,2,2]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr137,_fqr132,_fqr17,_fqr138,_fqr133,_fqr139,_fqr140],[5,58322795,59236715,1434254320,417415862,523351103,119373366,418340644,115027020,29178230,71892395,1016018676,597678032,188325250,620058774,44834342,7231660,597678032,19171085]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr137,_fqr132,_fqr17,_fqr138,_fqr133,_fqr139,_fqr136],[5,58322795,59236715,1434254320,417415862,523351103,119373366,418340644,115027020,29178230,71892395,1016018676,597678032,188325250,620058774,44834342,7231660,597678032,19171085]⟩,⟨[_fqr130,_fqr87,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr132,_fqr17,_fqr37,_fqr141,_fqr139,_fqr15,_fqr136],[5,58322795,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,188325250,620058774,66529322,7231660,597678032,59236715,19171085]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr37,_fqr141,_fqr139,_fqr144,_fqr145,_fqr136],[5,58322795,59236715,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,66529322,7231660,597678032,620058774,(-188325250),19171085]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr37,_fqr141,_fqr139,_fqr146,_fqr147,_fqr136],[15,174968385,177710145,4302762960,1252247586,554034633,1016018676,358120098,1255021932,345081060,87534690,215677185,777015420,199587966,21694980,1793034096,(-1671851072),188325250,57513255]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr37,_fqr141,_fqr139,_fqr148,_fqr149,_fqr136],[5,58322795,59236715,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,66529322,7231660,597678032,431733524,188325250,19171085]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr168,_fqr145],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,(-1860176322),(-564975750)]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr146,_fqr147],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,(-1671851072),188325250]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr148,_fqr149],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,1295200572,564975750]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr104,_fqr176,_fqr90,_fqr168,_fqr145],[5,59236715,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,7231660,44834342,58322795,19171085,597678032,74326929,(-597678032),777015420,(-620058774),(-188325250)]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr104,_fqr176,_fqr90,_fqr146,_fqr147],[15,177710145,4302762960,1252247586,358120098,1255021932,345081060,87534690,215677185,21694980,134503026,174968385,57513255,1793034096,222980787,(-1793034096),2331046260,(-1671851072),188325250]⟩,⟨[_fqr130,_fqr131,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr154,_fqr73,_fqr14,_fqr136,_fqr139,_fqr104,_fqr176,_fqr90,_fqr148,_fqr149],[5,59236715,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,7231660,44834342,58322795,19171085,597678032,74326929,(-597678032),777015420,431733524,188325250]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr13,_fqr179,_fqr48,_fqr110,_fqr137,_fqr132,_fqr180,_fqr156,_fqr181,_fqr154,_fqr76,_fqr136],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,1446332,44538488,3834217]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr13,_fqr179,_fqr48,_fqr110,_fqr137,_fqr132,_fqr180,_fqr156,_fqr181,_fqr182,_fqr40,_fqr136],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,40199492,1446332,3834217]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr32,_fqr3,_fqr13,_fqr179,_fqr48,_fqr110,_fqr137,_fqr132,_fqr180,_fqr156,_fqr181,_fqr183,_fqr141,_fqr136],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,40199492,1446332,3834217]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr17,_fqr190,_fqr184,_fqr14,_fqr185,_fqr191,_fqr186,_fqr192,_fqr189],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,(-158801680),69987354,71084058,597678032,8677992,597678032,23005302]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr17,_fqr190,_fqr184,_fqr14,_fqr185,_fqr186,_fqr192,_fqr191,_fqr189],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,(-158801680),69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr17,_fqr190,_fqr184,_fqr199,_fqr195,_fqr15,_fqr196,_fqr192,_fqr198],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,(-158801680),597678032,69987354,71084058,8677992,597678032,23005302]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr17,_fqr190,_fqr184,_fqr195,_fqr15,_fqr196,_fqr192,_fqr199,_fqr198],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,(-158801680),69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr190,_fqr184,_fqr157,_fqr195,_fqr201,_fqr202,_fqr192,_fqr207,_fqr204],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,216314604,(-158801680),916347048,69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr192,_fqr210,_fqr88,_fqr207],[3,112995150,860552592,108157302,191159626,131468780,69016212,17506938,379938378,43135437,(-79400840),458173524,34993677,35542029,4338996,298839016,11502651,414581281,298839016]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr32,_fqr3,_fqr13,_fqr6,_fqr98,_fqr215,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr210,_fqr88,_fqr99,_fqr216,_fqr217],[4,150660200,1075511061,29181904,430171208,92021616,8964105,1388583860,334042756,356993500,610898032,46658236,47389372,5785328,15336868,1368969700,1578841826,71892395,14378479]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr184,_fqr157,_fqr211,_fqr212,_fqr202,_fqr192,_fqr210,_fqr104,_fqr90,_fqr207],[3,112995150,860552592,108157302,191159626,131468780,69016212,17506938,43135437,(-79400840),458173524,34993677,35542029,4338996,298839016,11502651,414581281,466209252,298839016]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr2,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr17,_fqr258,_fqr259,_fqr260,_fqr18,_fqr198],[15,564975750,174968385,177710145,3142959494,450564218,410249843,801683368,95218466,345081060,87534690,215677185,633230630,1295200572,1159803466,(-1793034096),199587966,21694980,57513255]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr19,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr17,_fqr258,_fqr259,_fqr261,_fqr14,_fqr185,_fqr262,_fqr204],[15,564975750,3142959494,450564218,410249843,801683368,95218466,345081060,87534690,215677185,633230630,1295200572,1159803466,(-1793034096),199587966,174968385,177710145,21694980,57513255]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr259,_fqr157,_fqr270,_fqr15,_fqr269,_fqr189,_fqr90,_fqr276,_fqr88,_fqr277],[1,37665050,11664559,286850864,250819430,107542802,23005404,5835646,14378479,131468780,415662068,(-28528200),11847343,1446332,3834217,155403084,418340644,349537901,131468780]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr17,_fqr259,_fqr270,_fqr15,_fqr269,_fqr189,_fqr90,_fqr88,_fqr278],[5,188325250,58322795,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,431733524,(-597678032),66529322,59236715,7231660,19171085,777015420,74326929,597678032]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr31,_fqr32,_fqr19,_fqr4,_fqr13,_fqr7,_fqr179,_fqr17,_fqr259,_fqr270,_fqr15,_fqr269,_fqr189,_fqr90,_fqr279],[1,37665050,11664559,1534727742,974307397,18203680,375581668,483124470,23005404,14378479,5835646,1089316724,(-621020616),201362743,11847343,1446332,3834217,155403084,626856262]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr2,_fqr3,_fqr13,_fqr6,_fqr7,_fqr259,_fqr157,_fqr270,_fqr15,_fqr269,_fqr189,_fqr90,_fqr104,_fqr176,_fqr284],[1,37665050,11664559,286850864,250819430,107542802,23005404,5835646,14378479,131468780,415662068,(-28528200),11847343,1446332,3834217,155403084,349537901,131468780,418340644]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr102,_fqr110,_fqr17,_fqr259,_fqr270,_fqr15,_fqr269,_fqr189,_fqr166,_fqr216],[5,188325250,58322795,1434254320,417415862,119373366,418340644,115027020,29178230,702688491,74326929,431733524,(-597678032),66529322,59236715,7231660,19171085,71892395,597678032]⟩]
private theorem _fqk20:FQ.allOk 18 _fqc20=true:=by decide +kernel
@[reducible] private noncomputable def _fqc21:List FQ.C:=[⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr32,_fqr3,_fqr13,_fqr179,_fqr110,_fqr137,_fqr285,_fqr259,_fqr286,_fqr157,_fqr287,_fqr14,_fqr40,_fqr217,_fqr136],[12,451980600,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,(-827477400),139974708,17355984,43135437,46010604]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr3,_fqr13,_fqr48,_fqr285,_fqr259,_fqr157,_fqr287,_fqr14,_fqr40,_fqr49,_fqr291,_fqr292,_fqr293,_fqr136,_fqr294,_fqr88],[7,263655350,82931401,752799614,161037828,543910794,5204112,978565923,3005386954,(-403945010),81651913,10124324,443261441,317564121,441141856,20424761,26839519,1438032345,2005623451]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr32,_fqr3,_fqr13,_fqr7,_fqr259,_fqr286,_fqr157,_fqr287,_fqr14,_fqr40,_fqr293,_fqr136,_fqr104,_fqr176,_fqr90],[1,37665050,11847343,286850864,50080324,107542802,23005404,14378479,69830512,178351188,292385532,(-57706430),11664559,1446332,2917823,3834217,(-413947175),40652282,155403084]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr2,_fqr150,_fqr13,_fqr48,_fqr259,_fqr157,_fqr287,_fqr14,_fqr40,_fqr49,_fqr301,_fqr136,_fqr88,_fqr302,_fqr303],[1,37665050,11847343,403563784,352526586,19345082,23005404,77701542,(-48523312),55677884,31058938,11664559,1446332,63323063,2917823,3834217,407894361,107542802,355061472]⟩,⟨[_fqr130,_fqr1,_fqr131,_fqr42,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr157,_fqr287,_fqr14,_fqr40,_fqr49,_fqr312,_fqr313,_fqr136],[3,112995150,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,(-260653980),34993677,4338996,189969189,291139872,17506938,11502651]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr32,_fqr3,_fqr13,_fqr179,_fqr110,_fqr137,_fqr285,_fqr259,_fqr286,_fqr157,_fqr183,_fqr314,_fqr217,_fqr136],[12,451980600,139974708,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,827477400,17355984,43135437,46010604]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr31,_fqr32,_fqr3,_fqr13,_fqr48,_fqr259,_fqr286,_fqr157,_fqr183,_fqr314,_fqr49,_fqr292,_fqr293,_fqr136],[1,37665050,11664559,11847343,205546300,332642611,90732606,107542802,23005404,77701542,69830512,137698906,292385532,57706430,1446332,63323063,40652282,2917823,3834217]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr286,_fqr315,_fqr157,_fqr183,_fqr314,_fqr49,_fqr301,_fqr136],[4,150660200,46658236,47389372,1581150592,430171208,92021616,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,230825720,5785328,253292252,11671292,15336868]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr157,_fqr183,_fqr314,_fqr49,_fqr312,_fqr313,_fqr136],[3,112995150,34993677,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,260653980,4338996,189969189,291139872,17506938,11502651]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr31,_fqr32,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr157,_fqr183,_fqr314,_fqr49,_fqr312,_fqr313,_fqr136],[3,112995150,34993677,35542029,506141379,777367724,322628406,69016212,233104626,777387358,646522558,1735962492,1344008276,260653980,4338996,189969189,291139872,17506938,11502651]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr32,_fqr3,_fqr13,_fqr179,_fqr110,_fqr137,_fqr285,_fqr259,_fqr286,_fqr157,_fqr141,_fqr316,_fqr217,_fqr136],[12,451980600,139974708,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,17355984,827477400,43135437,46010604]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr31,_fqr32,_fqr3,_fqr13,_fqr48,_fqr259,_fqr286,_fqr157,_fqr141,_fqr316,_fqr49,_fqr292,_fqr293,_fqr136],[1,37665050,11664559,11847343,205546300,332642611,90732606,107542802,23005404,77701542,69830512,137698906,292385532,1446332,57706430,63323063,40652282,2917823,3834217]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr286,_fqr315,_fqr157,_fqr141,_fqr316,_fqr49,_fqr301,_fqr136],[4,150660200,46658236,47389372,1581150592,430171208,92021616,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,5785328,230825720,253292252,11671292,15336868]⟩,⟨[_fqr130,_fqr1,_fqr87,_fqr131,_fqr42,_fqr31,_fqr3,_fqr13,_fqr48,_fqr190,_fqr285,_fqr259,_fqr157,_fqr141,_fqr316,_fqr49,_fqr312,_fqr313,_fqr136],[3,112995150,34993677,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,4338996,260653980,189969189,291139872,17506938,11502651]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr285,_fqr258,_fqr259,_fqr286,_fqr168,_fqr145,_fqr262,_fqr317],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,(-1427391634),474581554,(-1273131472),(-903961200),34711968,92021208]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr285,_fqr258,_fqr259,_fqr286,_fqr146,_fqr147,_fqr262,_fqr317],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,(-1427391634),474581554,(-971811072),301320400,34711968,92021208]⟩,⟨[_fqr130,_fqr87,_fqr131,_fqr42,_fqr2,_fqr19,_fqr4,_fqr13,_fqr6,_fqr48,_fqr137,_fqr285,_fqr258,_fqr259,_fqr286,_fqr148,_fqr149,_fqr262,_fqr317],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,(-1427391634),474581554,369170272,903961200,34711968,92021208]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr319,_fqr213,_fqr14,_fqr410,_fqr411,_fqr412,_fqr413],[20,1158654080,14143396080,1088846196,3168781032,6165383244,2283105850,3292795450,2000,583660940,815514700,4714485360,11460773008,4323485678,991714720,193650060,2719967151,2719967151,764895820]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr319,_fqr213,_fqr417,_fqr418,_fqr411,_fqr419,_fqr420],[20,1158654080,14143396080,1088846196,3168781032,6165383244,2283105850,3292795450,2000,583660940,815514700,4714485360,11460773008,4323485678,991714720,193650060,2719967151,2719967151,764895820]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr319,_fqr213,_fqr417,_fqr423,_fqr411,_fqr424,_fqr420],[20,1158654080,14143396080,1088846196,3168781032,6165383244,2283105850,3292795450,2000,583660940,815514700,4714485360,11460773008,4323485678,991714720,193650060,2719967151,2719967151,764895820]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr319,_fqr213,_fqr424,_fqr417,_fqr423,_fqr411,_fqr420],[20,1158654080,14143396080,1088846196,3168781032,6165383244,2283105850,3292795450,2000,583660940,815514700,4714485360,11460773008,4323485678,2719967151,991714720,193650060,2719967151,764895820]⟩,⟨[_fqr385,_fqr1,_fqr53,_fqr2,_fqr428,_fqr3,_fqr13,_fqr6,_fqr7,_fqr390,_fqr98,_fqr215,_fqr213,_fqr233,_fqr429,_fqr425,_fqr423,_fqr411,_fqr430],[2,115865408,1414339608,669062083,123645061,100968960,200,58366094,81551470,396685888,163978846,30154549,229244718,943709062,99171472,236524644,19365006,99171472,76489582]⟩,⟨[_fqr385,_fqr53,_fqr3,_fqr13,_fqr6,_fqr102,_fqr48,_fqr110,_fqr387,_fqr190,_fqr184,_fqr213,_fqr438,_fqr396,_fqr439,_fqr436,_fqr415,_fqr426,_fqr192],[2,696930694,100968960,200,58366094,363432002,81551470,887810666,115865408,717408914,(-658559090),398965826,99171472,326951604,76489582,19365006,848560699,596410063,58095018]⟩,⟨[_fqr385,_fqr53,_fqr2,_fqr3,_fqr13,_fqr6,_fqr48,_fqr98,_fqr215,_fqr387,_fqr190,_fqr213,_fqr233,_fqr396,_fqr439,_fqr436,_fqr234,_fqr440,_fqr192],[6,3880683198,2412447711,302906880,600,175098282,244654410,1975677270,889025367,347596224,362335626,538338388,3543779737,980854812,229468746,58095018,297514416,458937492,174285054]⟩]
private theorem _fqk21:FQ.allOk 18 _fqc21=true:=by decide +kernel
@[reducible] private noncomputable def _fqc22:List FQ.C:=[⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr17,_fqr184,_fqr14,_fqr185,_fqr186,_fqr187,_fqr188,_fqr189],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr17,_fqr184,_fqr195,_fqr15,_fqr196,_fqr187,_fqr197,_fqr198],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr17,_fqr184,_fqr195,_fqr201,_fqr202,_fqr187,_fqr203,_fqr204],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr184,_fqr157,_fqr195,_fqr201,_fqr202,_fqr187,_fqr205,_fqr204],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,266117288,165944508,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr17,_fqr184,_fqr203,_fqr195,_fqr201,_fqr202,_fqr187,_fqr204],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,149419508,58322795,59236715,7231660,149419508,19171085]⟩,⟨[_fqr130,_fqr1,_fqr42,_fqr2,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr8,_fqr137,_fqr9,_fqr17,_fqr184,_fqr208,_fqr209,_fqr202,_fqr187,_fqr210],[3,112995150,733112600,173985522,135594673,97112018,225516388,69016212,17506938,43135437,100875193,146548151,127439992,106112124,108694376,34993677,35542029,4338996,70535706,11502651]⟩,⟨[_fqr130,_fqr42,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr48,_fqr110,_fqr132,_fqr184,_fqr227,_fqr228,_fqr144,_fqr229,_fqr230,_fqr192,_fqr207,_fqr226],[6,1721105184,216314604,382319252,262937560,138032424,35013876,34642903,51627971,829162562,225990300,(-158801680),69987354,71084058,162107220,23005302,8677992,571644056,384562040,26033976]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr9,_fqr184,_fqr233,_fqr228,_fqr144,_fqr229,_fqr230,_fqr234,_fqr235,_fqr226,_fqr145],[3,527056623,129990785,191159626,131468780,69016212,17506938,43135437,46442409,333495969,(-79400840),238148087,35542029,81053610,11502651,4338996,34993677,58547331,13016988,(-112995150)]⟩,⟨[_fqr130,_fqr42,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr102,_fqr48,_fqr184,_fqr228,_fqr229,_fqr230,_fqr234,_fqr235,_fqr226,_fqr146,_fqr147,_fqr88,_fqr205],[3,860552592,108157302,191159626,131468780,69016212,17506938,379938378,43135437,(-79400840),35542029,11502651,4338996,34993677,58547331,298839016,(-43388560),37665050,414581281,285822028]⟩,⟨[_fqr130,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr66,_fqr9,_fqr184,_fqr228,_fqr220,_fqr236,_fqr237,_fqr146,_fqr147,_fqr88,_fqr234,_fqr235,_fqr92],[3,286186038,322596906,31500,69016212,17506938,43135437,394343340,466209252,(-342275400),35542029,11502651,4338996,23005302,(-43388560),37665050,1048487703,34993677,48559017,394311840]⟩,⟨[_fqr130,_fqr42,_fqr31,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr213,_fqr228,_fqr220,_fqr236,_fqr237,_fqr146,_fqr147,_fqr234,_fqr235,_fqr94,_fqr90,_fqr28],[3,860552592,672617481,151459206,171169200,69016212,17506938,43135437,259138596,35542029,11502651,4338996,23005302,(-43388560),37665050,34993677,48559017,896517048,466209252,367295898]⟩,⟨[_fqr130,_fqr42,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr66,_fqr184,_fqr228,_fqr220,_fqr236,_fqr237,_fqr146,_fqr147,_fqr88,_fqr234,_fqr235,_fqr90,_fqr214],[3,262874560,191159626,131468780,69016212,17506938,43135437,597678032,(-79400840),35542029,11502651,4338996,23005302,(-43388560),37665050,522738583,34993677,48559017,466209252,489520730]⟩,⟨[_fqr130,_fqr42,_fqr32,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr184,_fqr228,_fqr229,_fqr230,_fqr234,_fqr235,_fqr226,_fqr146,_fqr147,_fqr104,_fqr90,_fqr205],[3,860552592,108157302,191159626,131468780,69016212,17506938,43135437,(-79400840),35542029,11502651,4338996,34993677,58547331,298839016,(-43388560),37665050,414581281,466209252,285822028]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr184,_fqr228,_fqr220,_fqr236,_fqr237,_fqr146,_fqr147,_fqr104,_fqr90,_fqr234,_fqr235,_fqr219],[3,262874560,489520730,191159626,131468780,69016212,17506938,43135437,(-79400840),35542029,11502651,4338996,23005302,(-43388560),37665050,522738583,466209252,34993677,48559017,597678032]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr3,_fqr4,_fqr13,_fqr6,_fqr48,_fqr110,_fqr9,_fqr132,_fqr184,_fqr233,_fqr228,_fqr229,_fqr230,_fqr234,_fqr235,_fqr226,_fqr149],[3,527056623,129990785,191159626,131468780,69016212,17506938,43135437,46442409,333495969,31941540,(-79400840),238148087,35542029,11502651,4338996,34993677,58547331,13016988,81053610]⟩,⟨[_fqr385,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr387,_fqr213,_fqr14,_fqr429,_fqr396,_fqr432,_fqr433,_fqr411,_fqr434],[20,14143396080,1088846196,3168781032,6165383244,2283105850,3292795450,2000,583660940,815514700,4714485360,1158654080,4323485678,382489389,609225331,12619427088,764895820,193650060,2139016971,580950180]⟩,⟨[_fqr385,_fqr53,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr215,_fqr387,_fqr213,_fqr429,_fqr396,_fqr432,_fqr433,_fqr411,_fqr226],[2,1414339608,55961742,200287576,547898780,228310585,329279545,200,58366094,81551470,460703764,16117158,115865408,405887129,99171472,1335554148,76489582,19365006,252150636,58095018]⟩,⟨[_fqr385,_fqr2,_fqr31,_fqr127,_fqr19,_fqr4,_fqr13,_fqr6,_fqr7,_fqr390,_fqr387,_fqr190,_fqr213,_fqr429,_fqr396,_fqr435,_fqr436,_fqr226,_fqr437,_fqr411],[6,3651830882,3357969532,472852272,684931755,987838635,600,175098282,244654410,1414345608,347596224,4243018824,838124803,297514416,2868052692,229468746,58095018,1147302251,688364759,471799470]⟩,⟨[_fqr385,_fqr2,_fqr127,_fqr428,_fqr3,_fqr13,_fqr6,_fqr7,_fqr8,_fqr390,_fqr9,_fqr387,_fqr190,_fqr213,_fqr429,_fqr396,_fqr435,_fqr436,_fqr226,_fqr411],[12,9451307040,1524554929,987838635,605813760,1200,350196564,489308820,29069246,2249840831,1765620401,695192448,10251658049,1676249606,595028832,5736105384,458937492,116190036,917874984,943598940]⟩]
private theorem _fqk22:FQ.allOk 19 _fqc22=true:=by decide +kernel
@[reducible] private noncomputable def _fqc23:List FQ.C:=[⟨[_fqr130,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr132,_fqr213,_fqr185,_fqr208,_fqr209,_fqr144,_fqr220,_fqr221,_fqr187,_fqr222],[5,1434254320,284357218,184678211,338672892,252432010,285282000,115027020,29178230,71892395,259005140,188325250,133058644,28177152,58322795,31059563,620058774,19171085,7231660,127724528,21694980]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr132,_fqr184,_fqr208,_fqr209,_fqr223,_fqr144,_fqr220,_fqr221,_fqr187,_fqr224],[7,2007956048,516757042,168382609,406516884,189664434,563135180,161037828,40849522,100649353,362607196,263655350,327480760,55670581,82931401,25981332,958249170,26839519,10124324,192281020,56354304]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr132,_fqr213,_fqr209,_fqr223,_fqr225,_fqr144,_fqr220,_fqr221,_fqr226,_fqr222],[7,2007956048,353016662,168382609,406516884,353404814,399394800,161037828,40849522,100649353,362607196,263655350,163740380,2675266,81651913,80256135,958249170,26839519,10124324,56354304,192281020]⟩,⟨[_fqr130,_fqr42,_fqr2,_fqr31,_fqr150,_fqr3,_fqr4,_fqr13,_fqr6,_fqr7,_fqr137,_fqr9,_fqr132,_fqr184,_fqr208,_fqr209,_fqr144,_fqr231,_fqr230,_fqr232,_fqr187],[9,2459677560,678160422,194176535,577083148,239268102,728617116,207048636,52520814,129406311,425549180,121980216,338985450,430219032,104981031,106626087,1245793158,34507953,13016988,69015906,250658082]⟩,⟨[_fqr130,_fqr42,_fqr32,_fqr3,_fqr13,_fqr6,_fqr98,_fqr215,_fqr184,_fqr228,_fqr220,_fqr236,_fqr237,_fqr146,_fqr147,_fqr88,_fqr234,_fqr235,_fqr99,_fqr238,_fqr239],[12,3226533183,87545712,1290513624,276064848,26892315,4165751580,1002128268,1070980500,142168116,46010604,17355984,92021208,(-173554240),150660200,4106909100,139974708,194236068,4736525478,215677185,43135437]⟩]
private theorem _fqk23:FQ.allOk 20 _fqc23=true:=by decide +kernel
end _FQCerts



section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG256x68p7a65db1022:MixRules62 .aux 256 ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x1 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 27 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 31 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 d3x0 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 d0x1 d0x2 d3x0 d5x0 d6x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 27 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 27 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 30 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3)
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d3x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d3x1 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d5x1 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d6x0)
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1)

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 1 hg cm h.q.hX d1x1 z0x1 h.q.hL ζ h.q.hv.2 h.q.hi d0x0 h.q.he.2 uk h.bi ut h.cz h.pay.pos h.pay.pole.1 h.pay.floor av)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2)
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (128) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 6 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 h.q.he.2 hg hw d2x0 d5x2 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x1 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 8 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 9 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 10 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1)
      ·rcases step53 r (257) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 hg d0x0 d2x0 d3x1 d3x3 d4x0)
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 h.q.he.2 d4x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1)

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
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 17 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 18 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 18 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 19 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 20 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 20 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 hg d2x1 d3x0)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 21 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu xmu wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0)
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 10 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0)
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 12 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0)
          ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d7x1 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 23 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x2 d8x1)
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0)
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0)
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk23 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk23 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 lmu g0x0 y2 y d0x0 d1x0)
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk23 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs xmu2 lmu xmu g0x0 y2 y d0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0)
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk23 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 8 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 9 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0)
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 10 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 11 ζ h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0)
          ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d7x1 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f20 _fqk23 4 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x2 d8x1)
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0)
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1)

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (255) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 h.q.he.2 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d1x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (179) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 7 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d2x0 d3x0)
      ·rcases step53 r (178) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0)
       ·rcases step53 w (333) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax1 wax2 d0x0 d0x2 d1x0 d3x0 d4x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d1x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d0x2 d1x0 d4x2)
      ·rcases step53 r (180) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 hg high.eq wax0 d3x1 d3x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d3x1 d4x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk20 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d0x2 d1x1 d1x2)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 1 ζ h.q.hc h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (213) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 9 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d5x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 h.q.he.2 d0x1 d2x0 d4x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost700x120q3:MixRules62 .psi 64 ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4)
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz az z0x0 z0x1 d0x1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x0 d3x1)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x2 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0)
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 21 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d4x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d3x3 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x2 d3x3)
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d6x0)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 31 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d7x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x1)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d7x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d3x3 d4x0 d5x0 d5x1 d5x5 ve vr)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d4x0 d5x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d5x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d5x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d3x1 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d0x1 d1x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x1)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d3x3 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d1x0 d5x0)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·rcases step53 k (15) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x1 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.floor un ue ezr erz az z0x0 z0x1 d0x1 d2x1 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor un ezr erz z0x0 z0x1 d0x1 d3x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.floor av rb ez ezr erz z0x0 z0x1 d0x1 d0x2)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d2x3)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ez ezr erz z0x0 z0x1 d1x1 d2x1)
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut av ez ezr erz z0x0 z0x1 d0x0 d1x1)
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1)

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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 16 hg d1x1 z0x1 cm h.q.hL ζ d0x0 h.q.hi h.q.hv.2 ie uk uv h.bi h.pay.pole.1 h.pay.pos h.cz h.pay.floor av)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 31 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x1 d0x0 d1x0 d1x2)
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 17 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 0 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x2 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 19 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0)
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 1 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 2 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 3 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 d0x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 20 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 22 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 4 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2 d0x1 d1x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 23 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d1x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 24 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1)
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 25 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1)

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
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1)
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 26 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax0 wax1 d1x0 d2x1)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 27 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 27 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 28 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 29 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 29 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 20 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 30 ζ h.q.hc h.q.he.1 h.b0 h.so h.cz h.pay.pos um ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3)
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu2 g0x0 wax2 d0x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu g0x0 wax2 d1x0 d2x2)
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk ur hs rv g0x0 wax0 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 15 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 16 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 17 ζ h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 22 ζ h.q.he.1 h.bi h.cz h.pay.pos um ut uv cm ie hk hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0)
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk22 18 ζ h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av ue cm ie hs lmu g0x0 y2 y d0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 23 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uk ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0)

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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 12 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 31 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2 d0x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x1 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 6 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0 d3x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax3 d0x3)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 13 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 4 ζ h.q.hc h.q.hL h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 h.q.he.2 hg high.eq wax0 d1x0 d3x1 d3x3)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d1x0 d2x0)
     ·rcases step53 r (46) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax2 d0x2 d2x0 d2x1 d3x0)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 a (0) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hi h.bi h.cz high.eq g0x0 wax1 wax2 d0x0 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 6 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d6x4)
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 T (99) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (24) with d9x0|d9x0
            ·rcases step53 p (30) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 14 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d10x0 d12x0)
               ·rcases step53 p (27) with d13x0|d13x0
                ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d2x1 d3x0 d5x0 d9x0 d13x0)
                ·rcases step53 k (52) with d14x0|d14x0
                 ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 15 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d14x0)
                 ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 h.q.he.2 un high.eq g0x0 wax0 d2x1 d3x0 d9x0 d10x0 d12x0 d14x0)
              ·rcases step53 p (27) with d12x0|d12x0
               ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d2x1 d3x0 d5x0 d9x0 d12x0)
               ·rcases step53 k (52) with d13x0|d13x0
                ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 15 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d13x0)
                ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 1 h.q.he.2 h.bi un high.eq g0x0 wax0 d2x1 d3x0 d9x0 d10x0 d11x0 d13x0)
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 7 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0 d5x0 d6x0 d7x0 d11x0 d12x0)
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 8 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d4x0 d5x0 d6x0 d7x0 d10x0 d11x0 d12x0)
              ·rcases step53 k (52) with d12x0|d12x0
               ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 15 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d5x0 d6x0 d7x0 d9x0 d11x0 d12x0)
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 10 un d8x0 d9x0)
           ·rcases step53 k (52) with d9x0|d9x0
            ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 15 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0)
            ·rcases step53 p (27) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 16 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d9x0 d10x0 d12x0)
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 10 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d5x0 d6x0 d7x0 d9x0 d11x0 d12x0)
              ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 11 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d5x0 d6x0 d7x0 d9x0 d11x0)
             ·rcases step53 b (0) with d11x0|d11x0
              ·rcases step53 i (0) with d12x0|d12x0
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 12 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d5x0 d6x0 d7x0 d8x0 d11x0 d12x0)
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 13 ζ h.q.hc h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0 d12x0)
              ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 14 ζ h.q.hc h.bi h.cz high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 11 un d4x0 d6x4)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (48) with d5x0|d5x0
        ·rcases step53 T (84) with d6x0|d6x0
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d2x1 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0 d7x0)
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 16 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 17 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d7x0)
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 18 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.floor ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1 d3x0 d4x0 d6x0)
       ·rcases step53 k (53) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
         ·rcases step53 r (44) with d7x0|d7x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 h.q.hv.1 ie high.w5 g0x0 wax0 d5x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 20 ζ h.q.hc h.bi h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d7x0 d8x0)
        ·rcases step53 r (44) with d6x0|d6x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 hg high.eq wax0 d4x2 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0)
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 3 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (158) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d1x1 d1x3 d2x0 d5x0)
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 22 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 23 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0 d6x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 4 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3 d2x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 17 lm high.eq g0x0 wax0 d1x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 25 ζ h.q.hc h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d2x0 d3x0 d5x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 h.q.he.2 d1x1 d2x0 d4x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 27 ζ h.q.hc h.q.hL h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1 d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0)
        ·rcases step53 k (69) with d5x0|d5x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 29 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d2x1 d3x0 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 eq7 y7 d1x1 d2x1 d4x0 d4x2 d5x0)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1)
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 6 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 7 ζ h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y y2 d0x0 d0x1)
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 8 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 9 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 10 ζ h.q.hL h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 11 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 12 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y y2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 14 ζ h.q.hL h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 15 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm la high.eq high.w2 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
