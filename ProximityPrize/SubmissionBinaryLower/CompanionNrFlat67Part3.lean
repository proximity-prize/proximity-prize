import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat67Part2
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 0)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.v 3)) (.mul 11 (.v 4))) (.mul 4 (.v 5))) (.v 6)) (.mul 28 (.v 7))) (.mul 6 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 11))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 14))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 10))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr12:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 12))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 20))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 18)) (.v 19))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 18))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.k 2))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 18)))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 15))) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 20))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr30:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 15))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 16)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 16))) (.mul 6 (.v 9))) (.mul 87 (.v 11))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 7)) (.v 14))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 16))) (.v 2))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 4)) (.v 22))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 4))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 11))) (.v 7))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 11))) (.k 2))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 16)) (.mul 2 (.v 4)))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 22)))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 10)) (.mul 15 (.v 0))) (.mul 93 (.v 17))) (.mul 22 (.v 1))) (.mul 27 (.v 16))) (.mul 13 (.v 2))) (.mul 22 (.v 9))) (.mul 299 (.v 11))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 21)))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.v 4) (.v 9))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 11)))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 12))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr55:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 13)) (.v 10))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 14))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 3)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 15))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 11 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 14)))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 15))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 0)))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 16))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr73:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 20))) (.mul 4 (.v 11))) (.mul 2 (.v 16))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 22))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 20)) (.v 16)) (.v 17)) (.v 1))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 14))) (.v 13))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 23))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 17))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 5)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 5)) (.v 7)) (.v 12)) (.mul 4 (.v 22))) (.v 23))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 0))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 12))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.v 6)) (.mul 2 (.v 17)))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 20))) (.mul 5 (.v 11))) (.mul 8 (.v 16))) (.v 12)) (.mul 24 (.v 21)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 16)) (.mul 2 (.v 17)))
private noncomputable def fr90:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 16)) (.v 20))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 21))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 16)) (.v 20))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 16))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 17)))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 16))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 20)))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 21))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 7)) (.mul 4 (.v 0))) (.mul 2 (.v 8))) (.v 1)) (.mul 11 (.v 9))) (.mul 4 (.v 2))) (.v 10)) (.mul 28 (.v 11))) (.mul 6 (.v 12))) (.mul 3 (.v 13)))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 17))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 19))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 20)))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr111:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 22))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 18))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 20))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 22)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 24))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.sub (.v 21) (.v 5))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 14))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.k 2))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 20)))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 22))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 23) (.mul 2 (.v 22)))))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 13))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 14)) (.v 15)) (.v 4)) (.v 6))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 16))) (.v 17))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 18))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 20))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr129:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 19))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 16)) (.v 21))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 15)) (.v 4)) (.v 22))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 18))) (.v 17))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 4)) (.v 22))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 1)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.v 21) (.k 1))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 21)))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 15) (.mul 2 (.v 14)))))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr141:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 18)))
private noncomputable def fr142:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 18))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 9)))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.add (.v 6) (.v 11))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 1))) (.v 4))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 5))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr154:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 1))) (.mul 3 (.v 4)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 1)) (.v 11))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 1))) (.mul 4 (.v 12))) (.v 4))
private noncomputable def fr158:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 7))) (.mul 28 (.v 13))) (.mul 6 (.v 9))) (.mul 12 (.v 14))) (.mul 6 (.v 2))) (.mul 87 (.v 1))) (.mul 9 (.v 0))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.mul 21 (.v 8))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 12)) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 5)) (.mul 4 (.v 4))) (.v 18))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 14))) (.v 10))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 19)) (.v 20))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 19))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 1))) (.k 2))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 14)) (.mul 2 (.v 19)))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 17)) (.v 19))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 15))) (.mul 2 (.v 12))) (.mul 2 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 5)) (.v 18))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 18))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 19)) (.v 20))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 19)))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 19))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 15))) (.mul 2 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 18))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 20))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.v 10))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 11)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 12)))
private noncomputable def fr180:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 11))) (.mul 6 (.v 7))) (.mul 87 (.v 9))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 3))) (.mul 21 (.v 8))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 19)) (.v 12))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 16)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 2))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 4)) (.v 21))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 13)) (.v 1)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr188:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 9))) (.v 19))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.mul 2 (.v 9))) (.k 2))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 11)) (.mul 2 (.v 4)))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 13)) (.mul 2 (.v 2))) (.mul 2 (.v 16))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 13)) (.mul 15 (.v 0))) (.mul 93 (.v 14))) (.mul 22 (.v 1))) (.mul 27 (.v 11))) (.mul 13 (.v 2))) (.mul 22 (.v 7))) (.mul 299 (.v 9))) (.mul 48 (.v 15))) (.mul 48 (.v 16))) (.mul 5 (.v 17))) (.mul 8 (.v 3))) (.v 19)) (.mul 24 (.v 18)))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 3))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 2)) (.v 6))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.mul 4 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 4) (.v 5)) (.v 11)) (.v 8)) (.v 12)) (.v 1))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 12))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 4)) (.v 13)) (.mul 2 (.v 2)))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 0))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 3)) (.v 15))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 16)) (.v 21))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 21)))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 20)) (.v 19))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 20))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.mul 2 (.v 19)))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 21))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr213:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 16))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr216:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 19)) (.v 15))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 17)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 4)) (.v 20))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 4)) (.v 20))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 19))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 19)))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 2))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 8)) (.v 9))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 10)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 11)))
private noncomputable def fr226:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 13))) (.mul 6 (.v 1))) (.mul 12 (.v 10))) (.mul 6 (.v 14))) (.mul 87 (.v 8))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 3))) (.mul 21 (.v 7))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 19)) (.v 11))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 2))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 12)) (.v 1)) (.v 14)) (.mul 2 (.v 8)))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 11))) (.v 21))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 8))) (.v 19))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 19)) (.k 4))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 4))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 2))) (.mul 2 (.v 16))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 17))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 13))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.v 10))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 12))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 11))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 17)) (.v 18))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 0)) (.v 3)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 16) (.mul 2 (.v 15)))))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 16)) (.v 17))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 13)) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 13))) (.v 10))
private noncomputable def fr249:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 11))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 15))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 18)))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 13)) (.v 0)) (.mul 5 (.v 14))) (.v 1)) (.v 11)) (.mul 2 (.v 2))) (.v 7)) (.mul 16 (.v 9))) (.mul 4 (.v 15))) (.v 17)) (.v 3)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr256:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr257:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 21))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 22))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 17))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 21)))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 22))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 22))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.add (.v 9) (.v 13))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 14)) (.v 19))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.v 3)) (.v 4)) (.mul 4 (.v 5)))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 0))) (.v 7)) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 11))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 12)) (.v 13)) (.v 9)) (.v 11))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2)) (.v 19))
private noncomputable def fr277:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 20))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 16))) (.mul 87 (.v 2))) (.mul 9 (.v 21))) (.mul 8 (.v 12))) (.mul 4 (.v 22))) (.mul 2 (.v 8))) (.mul 21 (.v 18))) (.mul 4 (.v 13))) (.k 0)
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 20)) (.v 14)) (.v 5))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 0) (.v 7)) (.v 12)) (.v 8)) (.v 9)) (.v 11))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 3 (.v 2))) (.mul 2 (.v 4))) (.v 15))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 7))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 17)) (.v 0)) (.v 16)) (.mul 2 (.v 2)))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 8) (.v 5)))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 14)) (.k 4))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 22))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr288:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 11))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.add (.v 12) (.v 13))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.v 14))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr293:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr294:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 7)) (.v 15))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 21)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 11)) (.mul 4 (.v 23))) (.v 8))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 2))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.v 21)
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 5))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 23)))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 7)) (.k 4))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 16)) (.v 0)) (.mul 5 (.v 19))) (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 9))) (.mul 4 (.v 20))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 13))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 16))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 18))
private noncomputable def fr307:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 18))) (.v 15))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 18)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 14)) (.k 4))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 16) (.mul 2 (.v 15)))))
private noncomputable def fr315:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 14))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 14))
private noncomputable def fr317:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 19)) (.v 20))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 4)) (.v 21))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 22))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 9))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 4)) (.v 21))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 10))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 20))) (.v 22))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 4))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr330:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 11))) (.mul 6 (.v 7))) (.mul 12 (.v 12))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 13))) (.mul 8 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 8))) (.mul 21 (.v 9))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr331:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 8)) (.v 5))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 19))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 17)) (.v 18))
private noncomputable def fr336:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 12)) (.mul 2 (.v 17)))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 4)) (.v 19))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr341:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 0))) (.v 3))
private noncomputable def fr343:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 4))
private noncomputable def fr344:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 3)))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 0)) (.v 10))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 8)) (.mul 2 (.v 0))) (.mul 4 (.v 11))) (.v 3))
private noncomputable def fr347:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 6))) (.mul 28 (.v 12))) (.mul 6 (.v 8))) (.mul 12 (.v 13))) (.mul 6 (.v 1))) (.mul 87 (.v 0))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 11))) (.mul 21 (.v 7))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr348:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 11)) (.v 5))
private noncomputable def fr349:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 4)) (.mul 4 (.v 3))) (.v 18))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr351:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 0))) (.k 2))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 13)) (.mul 2 (.v 19)))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 15))) (.mul 2 (.v 11))) (.mul 2 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 4)) (.v 18))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 3))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr358:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr359:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 7))) (.mul 6 (.v 8))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 1))) (.mul 9 (.v 11))) (.mul 8 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 21 (.v 6))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr360:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 4))
private noncomputable def fr361:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 15)) (.v 16)) (.v 17))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 3)) (.mul 4 (.v 2))) (.v 18))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.v 16)) (.v 17))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 10))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 16)))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 3)) (.v 18))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 17))) (.v 9))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 12)) (.v 8)) (.v 9)) (.v 10)) (.mul 2 (.v 13)))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr373:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 16))) (.mul 6 (.v 7))) (.mul 12 (.v 12))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 9))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr374:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 9)) (.v 5))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 10)) (.v 15)) (.v 11)) (.v 21))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 22))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 10))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 1))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 8)) (.v 18)) (.v 9)) (.v 10)) (.v 21))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 4)) (.v 22))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 8))
private noncomputable def fr383:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 21))
private noncomputable def fr384:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 8)) (.v 9)) (.v 10)) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 4 (.v 6))) (.mul 2 (.v 13)))
private noncomputable def fr386:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 14))) (.mul 6 (.v 7))) (.mul 12 (.v 8))) (.mul 6 (.v 15))) (.mul 87 (.v 1))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr387:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 10)) (.v 4))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 19)) (.v 11)) (.v 20))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 3)) (.mul 4 (.v 2))) (.v 21))
private noncomputable def fr390:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 11)) (.v 20))
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 15))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 11))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def fr394:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 3)) (.v 21))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 9))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.add (.v 8) (.v 9))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 12))
private noncomputable def fr399:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 8)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr400:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 8))) (.mul 6 (.v 7))) (.mul 87 (.v 11))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 21 (.v 10))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr401:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 19)) (.v 13))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 11))) (.v 19))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 14)) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 14)) (.v 0)) (.mul 5 (.v 15))) (.v 1)) (.v 8)) (.mul 2 (.v 2))) (.v 7)) (.mul 16 (.v 11))) (.mul 4 (.v 16))) (.v 9)) (.v 3)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 9))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr410:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 13))
private noncomputable def fr411:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 16))
private noncomputable def fr412:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 17)) (.v 18)) (.mul 2 (.v 19)))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.v 12))
private noncomputable def fr414:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr415:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 14))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 21)) (.v 18)) (.v 22))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 11))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 18)) (.v 22))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 4 (.v 19)))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 19))) (.v 9))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 13)) (.v 11))
private noncomputable def fr422:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 14)) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr424:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 12))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr425:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 16))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 15)) (.v 20))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 15)) (.v 20))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 15))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 19))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 19)))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 16))) (.v 9))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 21))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.v 1)) (.v 7)) (.v 8)) (.v 9)) (.mul 2 (.v 5)))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 17) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 20)))
private noncomputable def fr436:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 21))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 16))) (.mul 87 (.v 2))) (.mul 9 (.v 22))) (.mul 8 (.v 12))) (.mul 4 (.v 23))) (.mul 2 (.v 8))) (.mul 21 (.v 18))) (.mul 4 (.v 13))) (.k 0)
private noncomputable def fr437:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 21)) (.v 14)) (.v 5))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 7))) (.mul 2 (.v 12))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 24)))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 23))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 23))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 22))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 22))) (.mul 4 (.v 17)))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 15))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 11))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 13))
private noncomputable def fr446:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 14))
private noncomputable def fr447:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 15)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr448:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr449:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 7)) (.v 16))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 13))) (.v 8))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 2))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 4)) (.v 24))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 16))) (.v 23))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 17)) (.v 0)) (.mul 5 (.v 18))) (.v 1)) (.v 15)) (.mul 2 (.v 2))) (.v 9)) (.mul 16 (.v 10))) (.mul 4 (.v 19))) (.v 21)) (.v 3)) (.mul 2 (.add (.v 22) (.mul 2 (.v 20)))))
private noncomputable def fr457:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 21))
private noncomputable def fr458:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 13))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr459:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 12))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 17))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 16)) (.v 19))
private noncomputable def fr462:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 18)))
private noncomputable def fr463:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 17))
private noncomputable def fr464:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr465:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 19)) (.v 16))
private noncomputable def fr466:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 17)) (.v 18)) (.v 4))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 4 (.v 16)))
private noncomputable def fr469:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 17))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 19)) (.mul 24 (.v 18)))
private noncomputable def fr470:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr471:FQ.R:=.le (.k 0) (.add (.v 5) (.v 6))
private noncomputable def fr472:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr473:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr474:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 8))) (.mul 28 (.v 13))) (.mul 6 (.v 9))) (.mul 12 (.v 5))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 10))) (.mul 21 (.v 11))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr475:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 10)) (.v 7))
private noncomputable def fr476:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 19))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 4)) (.v 19))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 10))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 12)))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr482:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr483:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 15)) (.v 18)) (.v 16)) (.v 21))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 22))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 2))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 14)) (.v 15)) (.v 21))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 22))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 13)) (.v 11))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 14)) (.v 17)) (.v 15)) (.v 20))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 21))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 13)) (.v 14)) (.v 20))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 10)) (.v 21))
private noncomputable def fr498:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr499:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 3))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 0))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr502:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 8))
private noncomputable def fr503:FQ.R:=.le (.k 0) (.add (.v 9) (.v 10))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr505:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 16))) (.mul 87 (.v 7))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 3))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr506:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 3)) (.v 11))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 1))
private noncomputable def fr508:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 18)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr509:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 4)) (.v 20))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 8)) (.mul 4 (.v 21))) (.v 22))
private noncomputable def fr511:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 20))
private noncomputable def fr512:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 16))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.neg (.v 21))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 8)) (.v 22))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 0)) (.mul 5 (.v 15))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 16)) (.mul 16 (.v 7))) (.mul 4 (.v 17))) (.v 10)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr519:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 8))) (.mul 6 (.v 7))) (.mul 87 (.v 10))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr520:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 20)) (.v 13))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 10))) (.v 20))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 4))
private noncomputable def fr524:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 14)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 14)) (.v 0)) (.mul 5 (.v 16))) (.v 1)) (.v 8)) (.mul 2 (.v 2))) (.v 7)) (.mul 16 (.v 10))) (.mul 4 (.v 17))) (.v 9)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 12))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 14)))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 17))) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 17)) (.v 18)) (.mul 2 (.v 20)))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 17))) (.mul 4 (.v 15))) (.mul 2 (.v 21)))
private noncomputable def fr532:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 22))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr533:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 13))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 22)) (.v 23)) (.v 18)) (.v 21)) (.v 19)) (.v 24))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 14))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 14))) (.v 11))
private noncomputable def fr537:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 22)) (.v 17)) (.v 18)) (.v 24))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 4 (.v 20)))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 12)) (.v 11))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 23) (.mul 2 (.v 22)))))
private noncomputable def fr541:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 16)) (.mul 2 (.v 18)))
private noncomputable def fr542:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr543:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr544:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 18))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 16)) (.v 19)) (.v 17)) (.v 22))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 21)) (.v 16)) (.v 23))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 16)) (.v 23))
private noncomputable def fr549:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 15)) (.v 16)) (.v 22))
private noncomputable def fr550:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 18))) (.v 9))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.v 14))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 17)))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 19)))
private noncomputable def fr556:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 18))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr557:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 19))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 11))) (.v 17))
private noncomputable def fr559:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 17))) (.v 15))
private noncomputable def fr560:FQ.R:=.le (.k 0) (.sub (.add (.v 21) (.v 4)) (.v 24))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 19))) (.v 23))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 21))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 11))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 16)) (.v 18)) (.v 17)) (.v 21))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 16))
private noncomputable def fr566:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 23)))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 15)) (.v 16)) (.v 21))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 10)) (.v 22))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 10)) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 17))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 16))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 4 (.v 15)))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 17))) (.v 9))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 2)) (.v 9))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 13)) (.v 8)) (.v 10)) (.v 11)) (.mul 2 (.v 14)))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr582:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 17))) (.mul 6 (.v 7))) (.mul 12 (.v 13))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 10))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr583:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 10)) (.v 5))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 11)) (.v 16)) (.v 12)) (.v 22))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 23))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 8))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr588:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 1))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 8)) (.v 19)) (.v 10)) (.v 11)) (.v 22))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 14))) (.v 20))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 4)) (.v 23))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 12)) (.v 10)) (.v 13)) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr593:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 7))) (.mul 28 (.v 16))) (.mul 6 (.v 9))) (.mul 12 (.v 12))) (.mul 6 (.v 2))) (.mul 87 (.v 1))) (.mul 9 (.v 0))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 13))) (.mul 21 (.v 8))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr594:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 13)) (.v 6))
private noncomputable def fr595:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 19)) (.v 14)) (.v 20))
private noncomputable def fr596:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 5)) (.mul 4 (.v 4))) (.v 21))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 10))
private noncomputable def fr598:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 14)) (.v 20))
private noncomputable def fr599:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 3)) (.v 9)) (.v 2)) (.mul 2 (.v 1)))
private noncomputable def fr600:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 12)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr601:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 5)) (.v 21))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 2))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr604:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 5)) (.v 3))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 4 (.v 0))) (.v 6))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 5))) (.v 2)) (.v 6))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 14)))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 17))
private noncomputable def fr610:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr611:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 15))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 4)) (.v 21))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 7)) (.v 1)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 4))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 18))) (.v 13))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr618:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 11))
private noncomputable def fr619:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 9)))
private noncomputable def fr620:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 7))) (.mul 87 (.v 10))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 3))) (.mul 21 (.v 8))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr621:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 19)) (.v 9))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 18)) (.v 4)) (.v 20))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 4)) (.v 20))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 9))) (.v 21))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 10))) (.v 19))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 13)) (.mul 2 (.v 2))) (.mul 2 (.v 16))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 12)) (.mul 2 (.v 9))) (.v 17))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 13)) (.v 0)) (.mul 5 (.v 14))) (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 7)) (.mul 16 (.v 10))) (.mul 4 (.v 15))) (.v 17)) (.v 3)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr629:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 13)) (.mul 15 (.v 0))) (.mul 93 (.v 14))) (.mul 22 (.v 1))) (.mul 27 (.v 12))) (.mul 13 (.v 2))) (.mul 22 (.v 7))) (.mul 299 (.v 10))) (.mul 48 (.v 15))) (.mul 48 (.v 16))) (.mul 5 (.v 17))) (.mul 8 (.v 3))) (.v 19)) (.mul 24 (.v 18)))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 23))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 23))) (.mul 4 (.v 17)))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr633:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 21)) (.v 4)) (.v 22))
private noncomputable def fr634:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 22)))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 20)))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 13)) (.v 14)) (.mul 2 (.v 11)))
private noncomputable def fr638:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 10))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr639:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 11))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 14)) (.v 18))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 17))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 17)))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 17))) (.mul 4 (.v 11)))
private noncomputable def fr645:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.v 15))
private noncomputable def fr646:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr647:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 17) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr648:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr649:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 7)) (.v 16))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr651:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 3) (.v 16)))
private noncomputable def fr652:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 17)) (.v 0)) (.mul 5 (.v 19))) (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 9))) (.mul 4 (.v 20))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr653:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr654:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 19))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 19))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 13))) (.mul 2 (.v 17)))
private noncomputable def fr658:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr659:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 16))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 15)) (.v 20))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 21))) (.v 11))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 16))) (.v 22))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 10))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 20)))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 12)) (.v 11))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr667:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr668:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 17))) (.mul 2 (.v 15))) (.mul 2 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 15))) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr671:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr672:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 18)) (.v 15))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 4)) (.v 19))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 4)) (.v 19))
private noncomputable def fr675:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 18))
private noncomputable def fr676:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 3) (.v 15)))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 4 (.v 15)))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 16))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 12)) (.v 13))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 14))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 15))
private noncomputable def fr683:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 10))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 18))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr684:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 16))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 11) (.mul 2 (.v 10)))))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 10)) (.v 17)) (.v 12)) (.v 13))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 15)) (.v 19))
private noncomputable def fr689:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 15))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr690:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 13)) (.v 12))
private noncomputable def fr691:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 16) (.mul 2 (.v 14)))))
private noncomputable def fr692:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 11)) (.v 17))
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 14))
private noncomputable def fr694:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 18))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr695:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 16))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 20))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 17))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 7)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 8))) (.v 11))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 8)) (.v 16))
private noncomputable def fr702:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr703:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 3))) (.v 11))
private noncomputable def fr704:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 9))) (.mul 87 (.v 8))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr705:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 3)) (.v 14))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4)) (.v 17)) (.v 5)) (.v 22))
private noncomputable def fr707:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr708:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 1))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 23)) (.k 1))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 23))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 22))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 2)) (.k 1))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 1)))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 14)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr717:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 4)) (.v 20)) (.v 5)) (.v 23))
private noncomputable def fr718:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 18))) (.v 24))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 21)) (.v 3)) (.v 4)) (.v 23))
private noncomputable def fr720:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr721:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 8)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr722:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 9)) (.v 10)) (.v 4)) (.v 11))
private noncomputable def fr723:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 12))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 15))
private noncomputable def fr725:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 19))) (.mul 6 (.v 13))) (.mul 87 (.v 14))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr726:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 8)) (.v 21))
private noncomputable def fr727:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 9) (.v 10)) (.v 4)) (.v 22))
private noncomputable def fr728:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 14)) (.v 15)) (.mul 4 (.v 23))) (.v 12))
private noncomputable def fr729:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 19))) (.v 2))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.v 4)) (.v 22))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 21))) (.v 24))
private noncomputable def fr732:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 14))) (.v 8))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 19)) (.mul 2 (.v 4)))
private noncomputable def fr734:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 4))
private noncomputable def fr735:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 9)) (.v 3)) (.v 4)) (.v 11))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 17)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 21)))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 17)) (.mul 15 (.v 0))) (.mul 93 (.v 18))) (.mul 22 (.v 1))) (.mul 27 (.v 19))) (.mul 13 (.v 2))) (.mul 22 (.v 13))) (.mul 299 (.v 14))) (.mul 48 (.v 7))) (.mul 48 (.v 9))) (.mul 5 (.v 20))) (.mul 8 (.v 3))) (.v 8)) (.mul 24 (.v 10)))
private noncomputable def fr738:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 15)) (.v 16)) (.v 4)) (.v 17))
private noncomputable def fr739:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 18))
private noncomputable def fr740:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 19))
private noncomputable def fr741:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 20))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr742:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 21))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 19)) (.mul 4 (.v 22))) (.v 18))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 21))) (.v 23))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 22)))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 15)) (.v 3)) (.v 4)) (.v 17))
private noncomputable def fr747:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 17))) (.mul 6 (.v 13))) (.mul 87 (.v 18))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr748:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 8)) (.v 20))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 18)) (.v 21)) (.mul 4 (.v 22))) (.v 12))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 17))) (.v 2))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.v 1)) (.v 13)) (.mul 2 (.v 18)))
private noncomputable def fr752:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 20))) (.v 23))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 18))) (.v 8))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 21)) (.v 18)) (.v 22))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 17)) (.mul 2 (.v 20)))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 9)) (.v 10)) (.v 4))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 15)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 20)))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr759:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr760:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 22))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4)) (.v 19)) (.v 5)) (.v 23))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 22))) (.v 24))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 23))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 22)))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 18))) (.v 22)) (.v 13)) (.v 21)) (.v 18)) (.k 2))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 15))
private noncomputable def fr768:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.mul 6 (.v 19))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr769:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 8)) (.v 21))
private noncomputable def fr770:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 18))) (.v 2))
private noncomputable def fr771:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 12)) (.v 1)) (.v 19)) (.mul 2 (.v 13)))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 21))) (.v 23))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 13))) (.v 8))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 12) (.mul 2 (.v 13))) (.v 14)) (.v 19)) (.v 15)) (.v 13)))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 18)) (.mul 2 (.v 21)))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 14)))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 21)))
private noncomputable def fr778:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.v 20))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr780:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 15))) (.v 16))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 18))) (.mul 2 (.v 20)))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 19))
private noncomputable def fr783:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 17)) (.mul 4 (.v 14))) (.v 16))
private noncomputable def fr784:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 15)) (.mul 4 (.v 19))) (.v 24))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 15))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 15)) (.k 4))
private noncomputable def fr787:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 11))) (.v 14))
private noncomputable def fr788:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 15)) (.mul 4 (.v 19))) (.v 22))
private noncomputable def fr789:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 15))) (.mul 4 (.v 19)))
private noncomputable def fr790:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr791:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 21))) (.v 15))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 18))) (.v 22))
private noncomputable def fr793:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 4)))
private noncomputable def fr794:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 18)) (.k 1))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 21)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 18)))
private noncomputable def fr797:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 18)))
private noncomputable def fr798:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr799:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 3) (.v 14)))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 18)))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 16))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 17)))
private noncomputable def fr802:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 11))) (.mul 6 (.v 9))) (.mul 87 (.v 8))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 3))) (.mul 21 (.v 10))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr803:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 7)) (.v 12))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 9))
private noncomputable def fr805:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr806:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 3) (.v 7)))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 13)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.mul 4 (.v 12)))
private noncomputable def fr809:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 13)) (.mul 15 (.v 0))) (.mul 93 (.v 14))) (.mul 22 (.v 1))) (.mul 27 (.v 11))) (.mul 13 (.v 2))) (.mul 22 (.v 9))) (.mul 299 (.v 8))) (.mul 48 (.v 15))) (.mul 48 (.v 16))) (.mul 5 (.v 17))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 18)))
private noncomputable def fr810:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 18)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 20))) (.mul 6 (.v 14))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 21))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 8)) (.v 17))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 13)) (.v 15)) (.mul 4 (.v 22))) (.v 12))
private noncomputable def fr813:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 20))) (.v 2))
private noncomputable def fr814:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 14))
private noncomputable def fr815:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 17))) (.v 23))
private noncomputable def fr816:FQ.R:=.le (.k 0) (.add (.add (.v 18) (.mul 3 (.v 13))) (.v 8))
private noncomputable def fr817:FQ.R:=.le (.k 0) (.sub (.sub (.v 21) (.v 20)) (.mul 2 (.v 4)))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 18)) (.mul 15 (.v 0))) (.mul 93 (.v 19))) (.mul 22 (.v 1))) (.mul 27 (.v 20))) (.mul 13 (.v 2))) (.mul 22 (.v 14))) (.mul 299 (.v 13))) (.mul 48 (.v 7))) (.mul 48 (.v 9))) (.mul 5 (.v 21))) (.mul 8 (.v 3))) (.v 8)) (.mul 24 (.v 10)))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 8))) (.v 12)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr822:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 6))) (.mul 28 (.v 17))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr823:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 12)) (.v 5))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 9)) (.v 16)) (.v 10)) (.v 23))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 13))
private noncomputable def fr826:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 18))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 9))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 12))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.sub (.sub (.v 21) (.v 1)) (.mul 2 (.v 9)))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 12)) (.k 8))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 20)) (.v 8)) (.v 9)) (.v 23))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 15)) (.mul 2 (.v 7))) (.mul 2 (.v 12))) (.mul 4 (.v 5)))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr834:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 10)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr835:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 4)) (.v 13))
private noncomputable def fr836:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 14))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 16))
private noncomputable def fr838:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 20))) (.mul 6 (.v 15))) (.mul 87 (.v 8))) (.mul 9 (.v 21))) (.mul 8 (.v 11))) (.mul 4 (.v 22))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fr839:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 10)) (.v 18))
private noncomputable def fr840:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 16)) (.mul 4 (.v 9))) (.v 14))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 15))
private noncomputable def fr842:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 10)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.sub (.v 22) (.v 20)) (.mul 2 (.v 4)))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 9)))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 11)) (.v 3)) (.v 4)) (.v 13))
private noncomputable def fr846:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 19))) (.mul 22 (.v 1))) (.mul 27 (.v 20))) (.mul 13 (.v 2))) (.mul 22 (.v 15))) (.mul 299 (.v 8))) (.mul 48 (.v 21))) (.mul 48 (.v 11))) (.mul 5 (.v 22))) (.mul 8 (.v 3))) (.v 10)) (.mul 24 (.v 12)))
private noncomputable def fr847:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 19))) (.mul 6 (.v 14))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr848:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 8)) (.v 16))
private noncomputable def fr849:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 13)) (.v 21)) (.mul 4 (.v 22))) (.v 12))
private noncomputable def fr850:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 13))) (.v 8))
private noncomputable def fr851:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 21)) (.v 13)) (.v 22))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 8))
private noncomputable def fr853:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 17)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 16)))
private noncomputable def fr854:FQ.R:=.le (.k 0) (.add (.neg (.v 19)) (.v 20))
private noncomputable def fr855:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 8))) (.v 13)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr856:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr857:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr858:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 6))) (.mul 28 (.v 18))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 19))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 15))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr859:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 13)) (.v 5))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 9)) (.v 17)) (.v 10)) (.v 23))
private noncomputable def fr861:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 14))
private noncomputable def fr862:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 19))
private noncomputable def fr863:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr864:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 13)) (.k 8))
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 16)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr866:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 21))
private noncomputable def fr867:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.mul 6 (.v 14))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr868:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 8)) (.v 20))
private noncomputable def fr869:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 9) (.v 10)) (.v 4)) (.v 21))
private noncomputable def fr870:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 13)) (.v 22)) (.mul 4 (.v 23))) (.v 12))
private noncomputable def fr871:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.v 4)) (.v 21))
private noncomputable def fr872:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 20))) (.v 24))
private noncomputable def fr873:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 16) (.mul 2 (.v 13))) (.v 23)) (.v 14)) (.v 22)) (.v 13)) (.k 2))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.neg (.v 22))
private noncomputable def fr875:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.v 19))
private noncomputable def fr876:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 13))) (.v 8))
private noncomputable def fr877:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 16) (.mul 2 (.v 13))) (.v 22)) (.v 14)) (.v 21)) (.v 13)) (.k 2))
private noncomputable def fr878:FQ.R:=.le (.k 0) (.sub (.v 20) (.k 1))
private noncomputable def fr879:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 18)) (.mul 2 (.v 20)))
private noncomputable def fr880:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 16)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 20)))
private noncomputable def fr881:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 18)))
private noncomputable def fr882:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 14)) (.v 15)) (.v 9)) (.v 16))
private noncomputable def fr883:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 18)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 20))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 17))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr884:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 13)) (.v 5))
private noncomputable def fr885:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 15)) (.v 9)) (.v 22))
private noncomputable def fr886:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 9)) (.v 22))
private noncomputable def fr887:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 0)) (.v 7)) (.v 13)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr888:FQ.R:=.le (.k 0) (.add (.add (.v 18) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr889:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 18) (.mul 2 (.v 2))) (.v 4)) (.v 20)) (.v 3)) (.v 2)))
private noncomputable def fr890:FQ.R:=.le (.k 0) (.sub (.sub (.v 21) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr891:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 9))) (.mul 3 (.v 4)))
private noncomputable def fr892:FQ.R:=.le (.k 0) (.sub (.k 12) (.sub (.v 8) (.v 13)))
private noncomputable def fr893:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 14)) (.v 8)) (.v 9)) (.v 16))
private noncomputable def fr894:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.mul 6 (.v 19))) (.mul 87 (.v 12))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr895:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 8)) (.v 15))
private noncomputable def fr896:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr897:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 12))) (.v 8))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 16) (.mul 2 (.v 12))) (.v 22)) (.v 19)) (.v 13)) (.v 12)))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 16))
private noncomputable def fr900:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr901:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 13)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr902:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr903:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 8)) (.v 14))
private noncomputable def fr904:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 21))) (.v 9))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 2))
private noncomputable def fr906:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 17))
private noncomputable def fr907:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 14)) (.k 1))
private noncomputable def fr910:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 21)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr911:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 4))
private noncomputable def fr912:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 14))
private noncomputable def fr913:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 15)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 14)))
private noncomputable def fr914:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 15)) (.k 8))
private noncomputable def fr915:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 15))) (.mul 4 (.v 19)))
private noncomputable def fr916:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 19))) (.v 1)) (.v 20)) (.mul 2 (.v 2))) (.v 15)) (.mul 16 (.v 8))) (.mul 4 (.v 21))) (.v 22)) (.v 3)) (.mul 2 (.add (.v 12) (.mul 2 (.v 11)))))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.add (.neg (.v 20)) (.v 22))
private noncomputable def fr918:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 19)))
private noncomputable def fr919:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 19)) (.k 1))
private noncomputable def fr920:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 14)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr921:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 18)) (.k 1))
private noncomputable def fr922:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def fr923:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 2)) (.v 10))
private noncomputable def fr924:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr925:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 11))) (.mul 4 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr926:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 8)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 3))
private noncomputable def fr927:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 15))) (.mul 6 (.v 8))) (.mul 12 (.v 16))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 11))) (.mul 21 (.v 7))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr928:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 11)) (.v 5))
private noncomputable def fr929:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 12)) (.v 14)) (.v 13)) (.v 21))
private noncomputable def fr930:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 22))
private noncomputable def fr931:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 16))) (.v 9))
private noncomputable def fr932:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 16)) (.mul 2 (.v 12)))
private noncomputable def fr933:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.v 23)) (.k 1))
private noncomputable def fr934:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 23))
private noncomputable def fr935:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 9)) (.v 18)) (.v 11)) (.v 12)) (.v 21))
private noncomputable def fr936:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 4)) (.v 22))
private noncomputable def fr937:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr938:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 4)) (.v 2))
private noncomputable def fr939:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr940:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 1)) (.v 6))
private noncomputable def fr943:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 17)) (.k 1))
private noncomputable def fr944:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 16)) (.v 18))
private noncomputable def fr945:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 16)) (.mul 2 (.v 23)))
private noncomputable def fr946:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr947:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 18)) (.v 19))
private noncomputable def fr948:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 4)) (.v 15)) (.v 5)) (.v 6))
private noncomputable def fr949:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 18)) (.mul 4 (.v 19))) (.v 20))
private noncomputable def fr950:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 16))
private noncomputable def fr951:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 4 (.v 7))) (.mul 2 (.v 10)))
private noncomputable def fr953:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 11))) (.mul 6 (.v 8))) (.mul 12 (.v 12))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 13))) (.mul 8 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 9))) (.mul 21 (.v 7))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr954:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 9)) (.v 5))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 17))
private noncomputable def fr956:FQ.R:=.le (.k 0) (.add (.neg (.v 19)) (.mul 2 (.v 12)))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 12)) (.mul 2 (.v 18)))
private noncomputable def fr958:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 4)) (.v 17))
private noncomputable def fr959:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 6)) (.mul 5 (.v 11))) (.v 8)) (.v 12)) (.mul 2 (.v 19))) (.v 0)) (.mul 16 (.v 2))) (.mul 4 (.v 13))) (.v 15)) (.v 9)) (.mul 2 (.add (.v 16) (.mul 2 (.v 14)))))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr961:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 6))) (.mul 28 (.v 14))) (.mul 6 (.v 7))) (.mul 12 (.v 15))) (.mul 6 (.v 1))) (.mul 87 (.v 0))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 9))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr962:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 9)) (.v 5))
private noncomputable def fr963:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 17)) (.v 19)) (.v 10)) (.v 13)) (.v 11)) (.v 20))
private noncomputable def fr964:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 0))) (.mul 2 (.v 3))) (.v 21))
private noncomputable def fr965:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 8))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 15)) (.mul 2 (.v 10)))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 8)) (.v 17)) (.v 9)) (.v 10)) (.v 20))
private noncomputable def fr968:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 4)) (.v 21))
private noncomputable def fr969:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.mul 2 (.v 4))) (.k 1))
private noncomputable def fr970:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 11)) (.v 21))
private noncomputable def fr971:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr972:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr973:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr974:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr975:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 14)) (.v 21))
private noncomputable def fr976:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 14)) (.v 21))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 11)) (.v 22))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 15)) (.mul 2 (.v 22)))
private noncomputable def fr979:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 10)) (.v 22))
private noncomputable def fr980:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 12))) (.v 10))
private noncomputable def fr981:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 13))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 11))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr982:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 16)) (.v 17))
private noncomputable def fr983:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 15)) (.v 12)) (.v 18))
private noncomputable def fr984:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 12)) (.v 18))
private noncomputable def fr985:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 16))
private noncomputable def fr986:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 14) (.v 16)))
private noncomputable def fr987:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 12)) (.v 17))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 15) (.mul 2 (.v 13)))))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr990:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 10))) (.mul 4 (.v 9))) (.mul 2 (.v 18))) (.mul 21 (.v 17))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr991:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 19))
private noncomputable def fr992:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr993:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 14))
private noncomputable def fr994:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 14)) (.k 8))
private noncomputable def fr995:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 12)) (.v 19))
private noncomputable def fr996:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 10)) (.v 18)) (.v 12)) (.v 13))
private noncomputable def fr997:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr998:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 21)))
private noncomputable def fr999:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 4)) (.v 20))
private noncomputable def fr1000:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr1001:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 4)) (.v 18))
private noncomputable def fr1002:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 13))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 8))) (.mul 87 (.v 7))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 10))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1003:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 17)) (.v 18))
private noncomputable def fr1004:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 15)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr1005:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 8))
private noncomputable def fr1006:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 17)) (.mul 4 (.v 18))) (.v 19))
private noncomputable def fr1007:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 7))) (.v 17))
private noncomputable def fr1008:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 17)) (.k 8))
private noncomputable def fr1009:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 0)) (.mul 5 (.v 13))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 8)) (.mul 16 (.v 7))) (.mul 4 (.v 14))) (.v 10)) (.v 3)) (.mul 2 (.add (.v 16) (.mul 2 (.v 15)))))
private noncomputable def fr1010:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 10))
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 11))) (.mul 2 (.v 16)))
private noncomputable def fr1012:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 11))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1013:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 17)) (.v 18)) (.v 14)) (.v 16)) (.v 15)) (.v 19))
private noncomputable def fr1014:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr1015:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 0))
private noncomputable def fr1016:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 13)) (.v 14)) (.v 19))
private noncomputable def fr1017:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 7)) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.v 1))
private noncomputable def fr1018:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr1019:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 15)))
private noncomputable def fr1020:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr1021:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr1022:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1023:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 18))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1024:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 8))
private noncomputable def fr1025:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 0))
private noncomputable def fr1026:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.k 0))
private noncomputable def fr1027:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 13)))
private noncomputable def fr1028:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 18))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 19)))
private noncomputable def fr1029:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 7))
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 5))
private noncomputable def fr1032:FQ.R:=.le (.k 0) (.add (.v 6) (.v 7))
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr1034:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 12)) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.v 4))
private noncomputable def fr1035:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 9))) (.mul 28 (.v 14))) (.mul 6 (.v 12))) (.mul 12 (.v 6))) (.mul 6 (.v 1))) (.mul 87 (.v 3))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 7))) (.mul 2 (.v 13))) (.mul 21 (.v 10))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 13)) (.v 8))
private noncomputable def fr1037:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 0)) (.v 18)) (.v 19))
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 3 (.v 3))) (.mul 2 (.v 4))) (.v 20))
private noncomputable def fr1039:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 12)) (.v 21)) (.v 22)) (.mul 4 (.v 11))) (.v 19))
private noncomputable def fr1040:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 3))) (.v 22))
private noncomputable def fr1041:FQ.R:=.le (.k 0) (.add (.neg (.v 21)) (.mul 2 (.v 6)))
private noncomputable def fr1042:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 21)) (.mul 4 (.v 0))) (.mul 3 (.v 4)))
private noncomputable def fr1043:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 21)) (.v 16)) (.v 13)) (.v 0)) (.v 18))
private noncomputable def fr1044:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 5)) (.v 20))
private noncomputable def fr1045:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 7))
private noncomputable def fr1046:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr1047:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 12))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 15))
private noncomputable def fr1049:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 9)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 17))) (.mul 6 (.v 8))) (.mul 87 (.v 10))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1050:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 3)) (.v 13))
private noncomputable def fr1051:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 4)) (.v 22)) (.v 23))
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 24))
private noncomputable def fr1053:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 25))) (.v 23))
private noncomputable def fr1054:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 17)))
private noncomputable def fr1056:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 3))
private noncomputable def fr1057:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 11)))
private noncomputable def fr1058:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 22))
private noncomputable def fr1059:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 17)) (.mul 2 (.v 25))) (.v 20))
private noncomputable def fr1060:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 12)) (.v 24))
private noncomputable def fr1061:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.v 20))
private noncomputable def fr1062:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 4)) (.mul 11 (.v 5))) (.mul 4 (.v 6))) (.v 7)) (.mul 28 (.v 8))) (.mul 6 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr1063:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11))
private noncomputable def fr1064:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 12))
private noncomputable def fr1065:FQ.R:=.le (.k 0) (.add (.v 5) (.v 10))
private noncomputable def fr1066:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 11)))
private noncomputable def fr1067:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 8)) (.v 16))
private noncomputable def fr1068:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 17))) (.mul 4 (.v 10))) (.mul 2 (.v 18))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1069:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 18)) (.v 13))
private noncomputable def fr1070:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr1071:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 11))) (.v 22))
private noncomputable def fr1072:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 23)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr1073:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 23))
private noncomputable def fr1074:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 5)))
private noncomputable def fr1075:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private noncomputable def fr1076:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 11)))
private noncomputable def fr1077:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 17)) (.v 18)) (.v 0)) (.v 20))
private noncomputable def fr1078:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 18))) (.v 12)) (.v 22))
private noncomputable def fr1079:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1080:FQ.R:=.le (.k 0) (.add (.v 11) (.v 12))
private noncomputable def fr1081:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1082:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.v 10))
private noncomputable def fr1083:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 11))) (.mul 6 (.v 17))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 12))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1084:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 5))
private noncomputable def fr1085:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 11)))
private noncomputable def fr1086:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 10)))
private noncomputable def fr1087:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 7)))
private noncomputable def fr1088:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 8)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 11))) (.mul 13 (.v 2))) (.mul 22 (.v 17))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 12))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 20)))
private noncomputable def fr1089:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 5)))
private noncomputable def fr1090:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 7)) (.mul 4 (.v 1))) (.mul 2 (.v 8))) (.v 2)) (.mul 11 (.v 9))) (.mul 4 (.v 3))) (.v 10)) (.mul 28 (.v 11))) (.mul 6 (.v 12))) (.mul 3 (.v 13)))
private noncomputable def fr1091:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 14)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr1092:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1093:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.v 18))
private noncomputable def fr1094:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 16))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1095:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 15))
private noncomputable def fr1096:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr1097:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 2)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr1098:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 23))) (.v 22))
private noncomputable def fr1099:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 5))
private noncomputable def fr1100:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 9)))
private noncomputable def fr1101:FQ.R:=.le (.k 0) (.add (.v 7) (.k 1))
private noncomputable def fr1102:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 18)))
private noncomputable def fr1103:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 14)))
private noncomputable def fr1104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 19)) (.v 4)) (.v 0)) (.v 21))
private noncomputable def fr1105:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 23))) (.v 13))
private noncomputable def fr1106:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 8)) (.v 15))
private noncomputable def fr1107:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 16))) (.mul 4 (.v 10))) (.mul 2 (.v 17))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1108:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 17)) (.v 13))
private noncomputable def fr1109:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr1110:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 11))) (.v 21))
private noncomputable def fr1111:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 22)) (.mul 4 (.v 23))) (.v 20))
private noncomputable def fr1112:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 22))
private noncomputable def fr1113:FQ.R:=.le (.k 0) (.add (.v 1) (.k 1))
private noncomputable def fr1114:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 3))
private noncomputable def fr1115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 16)) (.v 17)) (.v 0)) (.v 19))
private noncomputable def fr1116:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 23))) (.v 10))
private noncomputable def fr1117:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 12)) (.v 21))
private noncomputable def fr1118:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 10))
private noncomputable def fr1119:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 15))) (.mul 2 (.v 0))) (.mul 2 (.v 16)))
private noncomputable def fr1120:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 15))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1121:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.v 11))
private noncomputable def fr1122:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1123:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 15)) (.v 13))
private noncomputable def fr1124:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr1125:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 23)) (.mul 4 (.v 24))) (.v 21))
private noncomputable def fr1126:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 16))
private noncomputable def fr1127:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 18)) (.v 15)) (.v 0)) (.v 20))
private noncomputable def fr1128:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 24))) (.v 10))
private noncomputable def fr1129:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 12)) (.v 22))
private noncomputable def fr1130:FQ.R:=.le (.k 0) (.add (.v 4) (.v 5))
private noncomputable def fr1131:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 12 (.v 4))) (.mul 6 (.v 11))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 13))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.mul 21 (.v 7))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1132:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 8))
private noncomputable def fr1133:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 15)) (.v 0)) (.v 17))
private noncomputable def fr1134:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 0)) (.v 17))
private noncomputable def fr1135:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 1)) (.v 10)) (.v 11)) (.mul 2 (.v 2)))
private noncomputable def fr1136:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 16))
private noncomputable def fr1137:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.mul 2 (.v 4)))
private noncomputable def fr1138:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr1139:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 18)) (.mul 4 (.v 0))) (.mul 3 (.v 3)))
private noncomputable def fr1140:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 16)))
private noncomputable def fr1141:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 2))) (.mul 3 (.v 5)))
private noncomputable def fr1142:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 4))) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 12 (.v 11))) (.mul 6 (.v 1))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 21 (.v 6))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1143:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 17)) (.v 7))
private noncomputable def fr1144:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 13) (.v 16)) (.v 0)) (.v 18)) (.v 19))
private noncomputable def fr1145:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 2))) (.mul 2 (.v 5))) (.v 20))
private noncomputable def fr1146:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 21)) (.v 17)) (.mul 4 (.v 7))) (.v 19))
private noncomputable def fr1147:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 2))) (.v 17))
private noncomputable def fr1148:FQ.R:=.le (.k 0) (.add (.neg (.v 21)) (.mul 2 (.v 11)))
private noncomputable def fr1149:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 2))
private noncomputable def fr1150:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 21)) (.mul 4 (.v 0))) (.mul 3 (.v 5)))
private noncomputable def fr1151:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 17)))
private noncomputable def fr1152:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 21)) (.v 13)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr1153:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 3)) (.v 20))
private noncomputable def fr1154:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 14))
private noncomputable def fr1155:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 5))) (.mul 2 (.v 1))) (.v 6)) (.mul 8 (.v 7)))
private noncomputable def fr1156:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 0))) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr1157:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 9)) (.v 7))
private noncomputable def fr1158:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 5) (.v 9)))
private noncomputable def fr1159:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 4))
private noncomputable def fr1160:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 11))
private noncomputable def fr1161:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 14))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1162:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 18)) (.v 19))
private noncomputable def fr1163:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 20))) (.v 21))
private noncomputable def fr1164:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 17)) (.mul 4 (.v 13))) (.v 19))
private noncomputable def fr1165:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 17))
private noncomputable def fr1166:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 20)))
private noncomputable def fr1167:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 14)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr1168:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 13))) (.v 10))
private noncomputable def fr1169:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 2)))
private noncomputable def fr1170:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1171:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 13))
private noncomputable def fr1172:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 15)))
private noncomputable def fr1173:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 17))) (.mul 2 (.v 13))) (.v 15)) (.mul 8 (.v 18)))
private noncomputable def fr1174:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 17))) (.v 15))
private noncomputable def fr1175:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 19))) (.mul 4 (.v 10))) (.mul 2 (.v 17))) (.mul 21 (.v 16))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1176:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 17)) (.v 14))
private noncomputable def fr1177:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 15))) (.v 12))
private noncomputable def fr1178:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 7))
private noncomputable def fr1179:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.v 4)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr1180:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 15)))
private noncomputable def fr1181:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 11))) (.mul 4 (.v 18)))
private noncomputable def fr1182:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 5 (.v 3))) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.mul 16 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 17)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1183:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 13)))
private noncomputable def fr1184:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 15))
private noncomputable def fr1185:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr1186:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 13)))
private noncomputable def fr1187:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 11))) (.mul 4 (.v 15)))
private noncomputable def fr1188:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 15))) (.v 10))
private noncomputable def fr1189:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 5 (.v 3))) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.mul 16 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 17)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr1190:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 1))) (.v 2))
private noncomputable def fr1191:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr1192:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 3)) (.v 8))
private noncomputable def fr1193:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 10)) (.v 5))
private noncomputable def fr1194:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 6) (.mul 3 (.v 3))) (.mul 2 (.v 11))) (.v 2))
private noncomputable def fr1195:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1196:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 13)))
private noncomputable def fr1197:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 0))) (.mul 3 (.v 11)))
private noncomputable def fr1198:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 4 (.v 14)))
private noncomputable def fr1199:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 15))
private noncomputable def fr1200:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 4)) (.v 2))
private noncomputable def fr1201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1202:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 13))) (.mul 4 (.v 3))) (.v 14))
private noncomputable def fr1203:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 16))) (.mul 6 (.v 8))) (.mul 87 (.v 13))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1204:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 3)) (.v 9))
private noncomputable def fr1205:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 20)) (.v 4)) (.v 21))
private noncomputable def fr1206:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 21))
private noncomputable def fr1207:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 23))) (.v 22))
private noncomputable def fr1208:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 5))
private noncomputable def fr1209:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 16)))
private noncomputable def fr1210:FQ.R:=.le (.k 0) (.neg (.v 23))
private noncomputable def fr1211:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 16)) (.mul 2 (.v 23))) (.v 19))
private noncomputable def fr1212:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 19))
private noncomputable def fr1213:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.v 3))
private noncomputable def fr1214:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 4)))
private noncomputable def fr1215:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 3))
private noncomputable def fr1216:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1217:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 6))
private noncomputable def fr1218:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 11))) (.mul 6 (.v 8))) (.mul 12 (.v 12))) (.mul 6 (.v 13))) (.mul 87 (.v 2))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 21 (.v 7))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1219:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 17)) (.v 5))
private noncomputable def fr1220:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 18)) (.v 0)) (.v 19))
private noncomputable def fr1221:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 20))
private noncomputable def fr1222:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 19))
private noncomputable def fr1223:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 12)))
private noncomputable def fr1224:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 0))) (.mul 3 (.v 3)))
private noncomputable def fr1225:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 21))) (.v 16))
private noncomputable def fr1226:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 4)) (.v 20))
private noncomputable def fr1227:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 16))
private noncomputable def fr1228:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 1)) (.v 9))
private noncomputable def fr1229:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1230:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 14))) (.mul 6 (.v 7))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 1))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1231:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 21))
private noncomputable def fr1232:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 12))
private noncomputable def fr1233:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 15)))
private noncomputable def fr1234:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 2))
private noncomputable def fr1235:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 22))) (.v 19))
private noncomputable def fr1236:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 5)) (.mul 5 (.v 14))) (.v 7)) (.v 15)) (.mul 2 (.v 8))) (.v 16)) (.mul 16 (.v 1))) (.mul 4 (.v 17))) (.v 19)) (.v 10)) (.mul 2 (.add (.v 20) (.mul 2 (.v 18)))))
private noncomputable def fr1237:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 19))
private noncomputable def fr1238:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr1239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1240:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 15))
private noncomputable def fr1241:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 16))
private noncomputable def fr1242:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 22))) (.v 21))
private noncomputable def fr1243:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 15)))
private noncomputable def fr1244:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 22))) (.v 13))
private noncomputable def fr1245:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 20)))
private noncomputable def fr1246:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 17)) (.v 12))
private noncomputable def fr1247:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 13))) (.v 19))
private noncomputable def fr1248:FQ.R:=.le (.k 0) (.neg (.v 20))
private noncomputable def fr1249:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 20))) (.v 10))
private noncomputable def fr1250:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 11)) (.v 19))
private noncomputable def fr1251:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 15)))
private noncomputable def fr1252:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 18))
private noncomputable def fr1253:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 20))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1254:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 17))
private noncomputable def fr1255:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 15))) (.v 22))
private noncomputable def fr1256:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 20))
private noncomputable def fr1257:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 16)) (.v 22))
private noncomputable def fr1258:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 21)))
private noncomputable def fr1259:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr1260:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr1261:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 7)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr1262:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr1263:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 1))) (.mul 28 (.v 13))) (.mul 6 (.v 2))) (.mul 12 (.v 14))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.mul 21 (.v 11))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1264:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 7)) (.v 19))
private noncomputable def fr1265:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 7)) (.mul 4 (.v 19))) (.v 20))
private noncomputable def fr1266:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr1267:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr1268:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 10)))
private noncomputable def fr1269:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 7)))
private noncomputable def fr1270:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 19))) (.v 17))
private noncomputable def fr1271:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 1)) (.mul 5 (.v 13))) (.v 2)) (.v 14)) (.mul 2 (.v 3))) (.v 8)) (.mul 16 (.v 9))) (.mul 4 (.v 15))) (.v 17)) (.v 4)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr1272:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 12)) (.mul 15 (.v 1))) (.mul 93 (.v 13))) (.mul 22 (.v 2))) (.mul 27 (.v 14))) (.mul 13 (.v 3))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 15))) (.mul 48 (.v 16))) (.mul 5 (.v 17))) (.mul 8 (.v 4))) (.v 7)) (.mul 24 (.v 18)))
private noncomputable def fr1273:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 17))
private noncomputable def fr1274:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 16))
private noncomputable def fr1275:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 9)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.mul 6 (.v 8))) (.mul 87 (.v 10))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1276:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 3)) (.v 13))
private noncomputable def fr1277:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 23))
private noncomputable def fr1278:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.mul 4 (.v 15)))
private noncomputable def fr1279:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.mul 2 (.v 15))) (.v 21))
private noncomputable def fr1280:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 12)) (.v 23))
private noncomputable def fr1281:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 9)) (.mul 15 (.v 0))) (.mul 93 (.v 17))) (.mul 22 (.v 1))) (.mul 27 (.v 18))) (.mul 13 (.v 2))) (.mul 22 (.v 8))) (.mul 299 (.v 10))) (.mul 48 (.v 19))) (.mul 48 (.v 20))) (.mul 5 (.v 21))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 22)))
private noncomputable def fr1282:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 9))) (.mul 3 (.v 11)))
private noncomputable def fr1283:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.v 11)) (.mul 8 (.v 13)))
private noncomputable def fr1284:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.v 11))
private noncomputable def fr1285:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 14))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1286:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 7)) (.v 13))
private noncomputable def fr1287:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr1288:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 14)))
private noncomputable def fr1289:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.mul 2 (.v 13))) (.v 19))
private noncomputable def fr1290:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 15)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 14))) (.mul 13 (.v 2))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 17))) (.mul 48 (.v 18))) (.mul 5 (.v 19))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 20)))
private noncomputable def fr1291:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 0))) (.v 1))
private noncomputable def fr1292:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 2)) (.v 7))
private noncomputable def fr1293:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 8))) (.mul 2 (.v 6))) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.v 10)) (.mul 8 (.v 4)))
private noncomputable def fr1294:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 2))) (.mul 2 (.v 10))) (.v 1))
private noncomputable def fr1295:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr1296:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.mul 2 (.v 8))) (.k 1))
private noncomputable def fr1297:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 9) (.v 0)))
private noncomputable def fr1298:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 11)) (.mul 2 (.v 6))) (.mul 2 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def fr1299:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr1300:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr1301:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 1))) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr1302:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 1))) (.v 10))
private noncomputable def fr1303:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.mul 2 (.v 8))) (.k 1))
private noncomputable def fr1304:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 0))) (.mul 3 (.v 6)))
private noncomputable def fr1305:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 10)))
private noncomputable def fr1306:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 4))) (.mul 2 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def fr1307:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 2)) (.v 7))
private noncomputable def fr1308:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.mul 2 (.v 13))) (.v 12)) (.mul 8 (.v 18)))
private noncomputable def fr1309:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1310:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 21)) (.v 22)) (.v 23))
private noncomputable def fr1311:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr1312:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 17) (.v 10)))
private noncomputable def fr1313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 17)) (.v 21)) (.v 22))
private noncomputable def fr1314:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 4 (.v 18)))
private noncomputable def fr1315:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.v 16)) (.mul 8 (.v 17)))
private noncomputable def fr1316:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 16))
private noncomputable def fr1317:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 17))
private noncomputable def fr1318:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 20)) (.v 21)) (.v 22))
private noncomputable def fr1319:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 16))) (.v 11))
private noncomputable def fr1320:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 17))) (.v 22))
private noncomputable def fr1321:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 10)))
private noncomputable def fr1322:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 15)) (.v 20)) (.v 21))
private noncomputable def fr1323:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 4 (.v 17)))
private noncomputable def fr1324:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 11)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.v 3))
private noncomputable def fr1325:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 8))) (.mul 28 (.v 13))) (.mul 6 (.v 11))) (.mul 12 (.v 5))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 12))) (.mul 21 (.v 9))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1326:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 12)) (.v 7))
private noncomputable def fr1327:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 16)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr1328:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 20))
private noncomputable def fr1329:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 11)) (.v 21)) (.v 22)) (.mul 4 (.v 10))) (.v 19))
private noncomputable def fr1330:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 22))
private noncomputable def fr1331:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 21)) (.v 15)) (.v 12)) (.v 17)) (.v 18))
private noncomputable def fr1332:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 4)) (.v 20))
private noncomputable def fr1333:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 2))
private noncomputable def fr1334:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 11 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.mul 28 (.v 10))) (.mul 6 (.v 11))) (.mul 3 (.v 12)))
private noncomputable def fr1335:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 8)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr1336:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 15))
private noncomputable def fr1337:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 10))) (.mul 3 (.v 17)))
private noncomputable def fr1338:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 8)) (.mul 4 (.v 13))) (.mul 2 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr1339:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 6))) (.mul 4 (.v 13))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr1340:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 4))) (.mul 28 (.v 5))) (.mul 6 (.v 6))) (.mul 12 (.v 7))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 11))) (.mul 8 (.v 21))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1341:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 13)) (.v 16))
private noncomputable def fr1342:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 21) (.v 22)) (.v 0)) (.v 23)) (.v 24))
private noncomputable def fr1343:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 6) (.mul 3 (.v 10))) (.mul 2 (.v 17))) (.v 25))
private noncomputable def fr1344:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 6)) (.v 8)) (.v 14)) (.mul 4 (.v 18))) (.v 24))
private noncomputable def fr1345:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 1))
private noncomputable def fr1346:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 10))) (.v 14))
private noncomputable def fr1347:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 2))
private noncomputable def fr1348:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 0))) (.v 17)) (.v 10)) (.v 6)) (.mul 2 (.v 13)))
private noncomputable def fr1349:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 6)) (.v 8)) (.v 21)) (.v 13)) (.v 0)) (.v 23))
private noncomputable def fr1350:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 15)) (.v 25))
private noncomputable def fr1351:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 17)))
private noncomputable def fr1352:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 16))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr1353:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 19))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1354:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 16)) (.v 12))
private noncomputable def fr1355:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 13))) (.v 23))
private noncomputable def fr1356:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 24)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr1357:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 24))
private noncomputable def fr1358:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 13)) (.v 8)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr1359:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 19)) (.v 16)) (.v 0)) (.v 21))
private noncomputable def fr1360:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 23))
private noncomputable def fr1361:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 6))
private noncomputable def fr1362:FQ.R:=.le (.k 0) (.add (.v 0) (.v 1))
private noncomputable def fr1363:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr1364:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 7)) (.mul 2 (.v 3))) (.mul 4 (.v 8))) (.v 4))
private noncomputable def fr1365:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 9)) (.mul 5 (.v 2))) (.mul 28 (.v 10))) (.mul 6 (.v 7))) (.mul 12 (.v 0))) (.mul 6 (.v 11))) (.mul 87 (.v 3))) (.mul 9 (.v 12))) (.mul 8 (.v 13))) (.mul 4 (.v 1))) (.mul 2 (.v 8))) (.mul 21 (.v 5))) (.mul 4 (.v 14))) (.k 0)
private noncomputable def fr1366:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 6))
private noncomputable def fr1367:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 13) (.v 14)) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr1368:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 14)) (.v 16)) (.v 19))
private noncomputable def fr1369:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 16)) (.v 19))
private noncomputable def fr1370:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 11))
private noncomputable def fr1371:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 7)) (.v 20)) (.v 15)) (.mul 4 (.v 6))) (.v 18))
private noncomputable def fr1372:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 3))) (.v 15))
private noncomputable def fr1373:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 1))
private noncomputable def fr1374:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 8) (.v 15)))
private noncomputable def fr1375:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 20)) (.v 13)) (.v 8)) (.v 16)) (.v 17))
private noncomputable def fr1376:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 12)))
private noncomputable def fr1377:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 14))) (.mul 2 (.v 0))) (.mul 2 (.v 15)))
private noncomputable def fr1378:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 14))) (.mul 2 (.v 11))) (.v 12)) (.mul 8 (.v 13)))
private noncomputable def fr1379:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 14))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1380:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 14))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1381:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 20)) (.v 13))
private noncomputable def fr1382:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr1383:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 12))) (.v 23))
private noncomputable def fr1384:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 20)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr1385:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 20))
private noncomputable def fr1386:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 12)) (.v 8)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr1387:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 20)))
private noncomputable def fr1388:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 18)) (.v 14)) (.v 0)) (.v 21))
private noncomputable def fr1389:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 23))
private noncomputable def fr1390:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 15))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1391:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 18)) (.v 14))
private noncomputable def fr1392:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr1393:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 12))) (.v 21))
private noncomputable def fr1394:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 18)) (.mul 4 (.v 14))) (.v 20))
private noncomputable def fr1395:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 18))
private noncomputable def fr1396:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 12)) (.v 8)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr1397:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 18)))
private noncomputable def fr1398:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 15)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr1399:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 21))
private noncomputable def fr1400:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 15))
private noncomputable def fr1401:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 11)) (.v 18))
private noncomputable def fr1402:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.v 19)) (.mul 8 (.v 20)))
private noncomputable def fr1403:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 17))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1404:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 16))
private noncomputable def fr1405:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 21) (.v 22)) (.v 0)) (.v 23))
private noncomputable def fr1406:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 11))) (.mul 2 (.v 19))) (.v 24))
private noncomputable def fr1407:FQ.R:=.le (.k 0) (.sub (.add (.v 21) (.v 0)) (.v 23))
private noncomputable def fr1408:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 20))
private noncomputable def fr1409:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 14))) (.mul 4 (.v 20)))
private noncomputable def fr1410:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 15)) (.v 24))
private noncomputable def fr1411:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 21))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 14)) (.mul 24 (.v 22)))
private noncomputable def fr1412:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 3))
private noncomputable def fr1413:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 13)))
private noncomputable def fr1414:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 15))
private noncomputable def fr1415:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.v 13)) (.mul 8 (.v 17)))
private noncomputable def fr1416:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1417:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr1418:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 13))) (.v 11))
private noncomputable def fr1419:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 20)) (.v 21))
private noncomputable def fr1420:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 10)))
private noncomputable def fr1421:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 10)) (.mul 24 (.v 19)))
private noncomputable def fr1422:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1423:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.v 15))
private noncomputable def fr1424:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1425:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 22))) (.v 21))
private noncomputable def fr1426:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 0))) (.v 15)) (.v 11)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1427:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 22))
private noncomputable def fr1428:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 14)) (.mul 24 (.v 20)))
private noncomputable def fr1429:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 15))
private noncomputable def fr1430:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 17)))
private noncomputable def fr1431:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 19))
private noncomputable def fr1432:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 20))) (.mul 2 (.v 21)))
private noncomputable def fr1433:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 22))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 20))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr1434:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 16))
private noncomputable def fr1435:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 17))) (.v 24))
private noncomputable def fr1436:FQ.R:=.le (.k 0) (.sub (.v 21) (.v 0))
private noncomputable def fr1437:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 13))
private noncomputable def fr1438:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 6)))
private noncomputable def fr1439:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 3))
private noncomputable def fr1440:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 14))) (.v 17)) (.v 9)) (.v 5)) (.mul 2 (.v 12)))
private noncomputable def fr1441:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 18)))
private noncomputable def fr1442:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 15)) (.v 24))
private noncomputable def fr1443:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 22))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 23)))
private noncomputable def fr1444:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 11))
private noncomputable def fr1445:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 6))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1446:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 4))) (.mul 28 (.v 5))) (.mul 6 (.v 6))) (.mul 12 (.v 7))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 11))) (.mul 8 (.v 20))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1447:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 6) (.mul 3 (.v 10))) (.mul 2 (.v 17))) (.v 22))
private noncomputable def fr1448:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 6)) (.v 8)) (.v 14)) (.mul 4 (.v 24))) (.v 23))
private noncomputable def fr1449:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 1))
private noncomputable def fr1450:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 7)))
private noncomputable def fr1451:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 24))
private noncomputable def fr1452:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 15)) (.v 22))
private noncomputable def fr1453:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 3)) (.mul 15 (.v 4))) (.mul 93 (.v 5))) (.mul 22 (.v 6))) (.mul 27 (.v 7))) (.mul 13 (.v 8))) (.mul 22 (.v 9))) (.mul 299 (.v 10))) (.mul 48 (.v 11))) (.mul 48 (.v 20))) (.mul 5 (.v 12))) (.mul 8 (.v 13))) (.v 14)) (.mul 24 (.v 21)))
private noncomputable def fr1454:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 11)))
private noncomputable def fr1455:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 8))) (.mul 4 (.v 10))) (.mul 4 (.v 6))) (.mul 2 (.v 13)))
private noncomputable def fr1456:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 4))) (.mul 28 (.v 14))) (.mul 6 (.v 8))) (.mul 12 (.v 15))) (.mul 6 (.v 1))) (.mul 87 (.v 2))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1457:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 20)) (.v 7))
private noncomputable def fr1458:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 2))) (.mul 2 (.v 5))) (.v 21))
private noncomputable def fr1459:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 8)) (.v 9)) (.v 20)) (.mul 4 (.v 7))) (.v 22))
private noncomputable def fr1460:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 11))
private noncomputable def fr1461:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 2))) (.v 20))
private noncomputable def fr1462:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 15)))
private noncomputable def fr1463:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 0))) (.v 5)) (.v 2)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr1464:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 12)) (.mul 15 (.v 4))) (.mul 93 (.v 14))) (.mul 22 (.v 8))) (.mul 27 (.v 15))) (.mul 13 (.v 9))) (.mul 22 (.v 1))) (.mul 299 (.v 2))) (.mul 48 (.v 16))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 10))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr1465:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 18))
private noncomputable def fr1466:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 2))) (.mul 2 (.v 8))) (.v 1))
private noncomputable def fr1467:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr1468:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.mul 2 (.v 9))) (.k 1))
private noncomputable def fr1469:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 10)) (.mul 2 (.v 6))) (.mul 2 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def fr1470:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr1471:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 2))) (.mul 2 (.v 6))) (.v 1))
private noncomputable def fr1472:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr1473:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 5))) (.v 6)) (.v 2)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1474:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 5)) (.v 10))
private noncomputable def fr1475:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 8)) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 10)))
private noncomputable def fr1476:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 3)) (.v 1))
private noncomputable def fr1477:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 0)) (.v 1))
private noncomputable def fr1478:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 6))
private noncomputable def fr1479:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.mul 2 (.v 7))) (.k 1))
private noncomputable def fr1480:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 2)) (.v 1)) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr1481:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 9) (.v 10)))
private noncomputable def fr1482:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 4)) (.v 11))
private noncomputable def fr1483:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def fr1484:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 3)) (.v 6))
private noncomputable def fr1485:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 11))) (.v 10)) (.mul 8 (.v 16)))
private noncomputable def fr1486:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr1487:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr1488:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 22)))
private noncomputable def fr1489:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 19)) (.v 20))
private noncomputable def fr1490:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 22))) (.mul 4 (.v 16)))
private noncomputable def fr1491:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 16))) (.v 11))
private noncomputable def fr1492:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 7) (.v 4)))
private noncomputable def fr1493:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 1)) (.v 6))
private noncomputable def fr1494:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 16))) (.v 15)) (.mul 8 (.v 18)))
private noncomputable def fr1495:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr1496:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1497:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 17))
private noncomputable def fr1498:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr1499:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 5))
private noncomputable def fr1500:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 15)))
private noncomputable def fr1501:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 15)) (.v 16)) (.v 0)) (.v 17))
private noncomputable def fr1502:FQ.R:=.le (.k 0) (.v 22)
private noncomputable def fr1503:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 21))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1504:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 20))
private noncomputable def fr1505:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 0)) (.v 23))
private noncomputable def fr1506:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 19)) (.mul 4 (.v 18))) (.v 24))
private noncomputable def fr1507:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 23))
private noncomputable def fr1508:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 3))
private noncomputable def fr1509:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 15)) (.v 4)) (.v 0)) (.v 17))
private noncomputable def fr1510:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 14))) (.mul 4 (.v 22)))
private noncomputable def fr1511:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 19)) (.v 24))
private noncomputable def fr1512:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 15))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 14)) (.mul 24 (.v 16)))
private noncomputable def fr1513:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 16))) (.v 15)) (.mul 8 (.v 19)))
private noncomputable def fr1514:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1515:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 21)) (.v 0)) (.v 22))
private noncomputable def fr1516:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 15))) (.v 23))
private noncomputable def fr1517:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 0)) (.v 22))
private noncomputable def fr1518:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 14))) (.mul 4 (.v 19)))
private noncomputable def fr1519:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 16)) (.v 23))
private noncomputable def fr1520:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 20))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 14)) (.mul 24 (.v 21)))
private noncomputable def fr1521:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 0)) (.v 21))
private noncomputable def fr1522:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr1523:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 0)) (.v 21))
private noncomputable def fr1524:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 16)) (.v 22))
private noncomputable def fr1525:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 8)) (.v 14))
private noncomputable def fr1526:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 11))) (.v 16)) (.mul 8 (.v 17)))
private noncomputable def fr1527:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1528:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 15)) (.v 12))
private noncomputable def fr1529:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 0)) (.v 20))
private noncomputable def fr1530:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 11)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr1531:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 0)) (.v 20))
private noncomputable def fr1532:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.k 2))
private noncomputable def fr1533:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 16)) (.v 8)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr1534:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 17))
private noncomputable def fr1535:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 22))) (.mul 4 (.v 17)))
private noncomputable def fr1536:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 1)) (.mul 15 (.v 2))) (.mul 93 (.v 3))) (.mul 22 (.v 4))) (.mul 27 (.v 5))) (.mul 13 (.v 6))) (.mul 22 (.v 7))) (.mul 299 (.v 8))) (.mul 48 (.v 9))) (.mul 48 (.v 18))) (.mul 5 (.v 10))) (.mul 8 (.v 15))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr1537:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 20))) (.v 16)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr1538:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 17))
private noncomputable def fr1539:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1540:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 24))) (.v 23))
private noncomputable def fr1541:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 5))
private noncomputable def fr1542:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 15)) (.v 11)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1543:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 15)) (.mul 8 (.v 17)))
private noncomputable def fr1544:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 17))
private noncomputable def fr1545:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 17))) (.v 23))
private noncomputable def fr1546:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 15)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1547:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 14)))
private noncomputable def fr1548:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 20))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 21)))
private noncomputable def fr1549:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 5))) (.v 2))
private noncomputable def fr1550:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 3)) (.mul 4 (.v 2))) (.v 6))
private noncomputable def fr1551:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 7) (.v 8)))
private noncomputable def fr1552:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 5)) (.v 9))
private noncomputable def fr1553:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 8))) (.mul 4 (.v 9)))
private noncomputable def fr1554:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 3)) (.v 6))
private noncomputable def fr1555:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1556:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1557:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 0))
private noncomputable def fr1558:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 19))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 20)))
private noncomputable def fr1559:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 15))
private noncomputable def fr1560:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 15))) (.v 23))
private noncomputable def fr1561:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 4)) (.v 22))
private noncomputable def fr1562:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 16)) (.v 23))
private noncomputable def fr1563:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 18))
private noncomputable def fr1564:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr1565:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 21))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1566:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 21) (.v 22)) (.v 14)) (.v 23))
private noncomputable def fr1567:FQ.R:=.le (.k 0) (.sub (.add (.v 21) (.v 14)) (.v 23))
private noncomputable def fr1568:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 0))
private noncomputable def fr1569:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr1570:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 21))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 22)))
private noncomputable def fr1571:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 4)) (.v 18)) (.v 5)) (.v 21))
private noncomputable def fr1572:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 4)) (.v 22))
private noncomputable def fr1573:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 23))) (.v 24))
private noncomputable def fr1574:FQ.R:=.le (.k 0) (.neg (.v 25))
private noncomputable def fr1575:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 21))
private noncomputable def fr1576:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 25)))
private noncomputable def fr1577:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 15)) (.v 24))
private noncomputable def fr1578:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.mul 2 (.v 6))) (.k 1))
private noncomputable def fr1579:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 19))
private noncomputable def fr1580:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 15)) (.mul 8 (.v 18)))
private noncomputable def fr1581:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 11))) (.v 10))
private noncomputable def fr1582:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 12))) (.mul 2 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr1583:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 12))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1584:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 12))) (.mul 21 (.v 14))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1585:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 11)) (.v 15)) (.v 13)) (.v 18))
private noncomputable def fr1586:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 13))
private noncomputable def fr1587:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 19)) (.k 4))
private noncomputable def fr1588:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 12)) (.v 11)) (.v 18))
private noncomputable def fr1589:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 16))) (.mul 5 (.v 9))) (.mul 8 (.v 12))) (.v 19)) (.mul 24 (.v 17)))
private noncomputable def fr1590:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.v 12))
private noncomputable def fr1591:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr1592:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 15))) (.mul 4 (.v 10))) (.mul 2 (.v 14))) (.mul 21 (.v 13))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1593:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 11))
private noncomputable def fr1594:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 0)) (.v 17))
private noncomputable def fr1595:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 17))
private noncomputable def fr1596:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.v 18)) (.k 4))
private noncomputable def fr1597:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 5 (.v 3))) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.mul 16 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 14)) (.mul 2 (.add (.v 16) (.mul 2 (.v 15)))))
private noncomputable def fr1598:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 14))) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr1599:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 11))) (.mul 2 (.v 16)))
private noncomputable def fr1600:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 11))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1601:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 13))
private noncomputable def fr1602:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 17)) (.v 18)) (.v 12)) (.v 16)) (.v 15)) (.v 20))
private noncomputable def fr1603:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.v 19)) (.k 4))
private noncomputable def fr1604:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 14)) (.v 12)) (.v 20))
private noncomputable def fr1605:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 19))
private noncomputable def fr1606:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 19))) (.v 18))
private noncomputable def fr1607:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 19)))
private noncomputable def fr1608:FQ.R:=.le (.k 0) (.add (.v 3) (.v 4))
private noncomputable def fr1609:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 7)))
private noncomputable def fr1610:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 5))) (.mul 28 (.v 11))) (.mul 6 (.v 12))) (.mul 12 (.v 3))) (.mul 6 (.v 13))) (.mul 87 (.v 6))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 16))) (.mul 21 (.v 8))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1611:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 1)) (.v 9))
private noncomputable def fr1612:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 18)) (.v 19))
private noncomputable def fr1613:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 3 (.v 6))) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr1614:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 10)) (.v 12)) (.v 13)) (.mul 2 (.v 6)))
private noncomputable def fr1615:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 12)) (.v 20)) (.v 1)) (.mul 4 (.v 9))) (.v 19))
private noncomputable def fr1616:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr1617:FQ.R:=.le (.k 0) (.add (.neg (.v 20)) (.mul 2 (.v 3)))
private noncomputable def fr1618:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 20)) (.mul 4 (.v 0))) (.mul 3 (.v 7)))
private noncomputable def fr1619:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 1)) (.k 4))
private noncomputable def fr1620:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 20)) (.v 15)) (.v 16)) (.v 0)) (.v 18))
private noncomputable def fr1621:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 15))
private noncomputable def fr1622:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 16))
private noncomputable def fr1623:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr1624:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 20))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 17))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1625:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 13)) (.v 18))
private noncomputable def fr1626:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 14)) (.v 22)) (.v 23))
private noncomputable def fr1627:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr1628:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 13)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr1629:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 13)) (.k 4))
private noncomputable def fr1630:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 7)) (.v 20)) (.v 12)) (.v 14)) (.v 22))
private noncomputable def fr1631:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 18))) (.v 11))
private noncomputable def fr1632:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 0)) (.v 13))
private noncomputable def fr1633:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 18))) (.mul 2 (.v 0))) (.mul 2 (.v 19)))
private noncomputable def fr1634:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 18))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr1635:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 11))) (.mul 4 (.v 10))) (.mul 2 (.v 18))) (.mul 21 (.v 17))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fr1636:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 21))
private noncomputable def fr1637:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 0)) (.v 20)) (.v 19)) (.v 13))
private noncomputable def fr1638:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 22))) (.v 15))
private noncomputable def fr1639:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 1)) (.v 4)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr1640:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 4)) (.v 6)) (.v 14)) (.mul 4 (.v 21))) (.v 23))
private noncomputable def fr1641:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 14))
private noncomputable def fr1642:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 22)))
private noncomputable def fr1643:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 14)) (.k 4))
private noncomputable def fr1644:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 11)) (.v 18)) (.v 0)) (.v 13))
private noncomputable def fr1645:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 21))) (.v 10))
private noncomputable def fr1646:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 16))
private noncomputable def fr1647:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 16)))
private noncomputable def fr1648:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 19))
private noncomputable def fr1649:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr1650:FQ.R:=.le (.k 0) (.sub (.v 19) (.k 1))
private noncomputable def fr1651:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 16)))
private noncomputable def fr1652:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 5 (.v 3))) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.mul 16 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 18)) (.mul 2 (.add (.v 12) (.mul 2 (.v 11)))))
private noncomputable def fr1653:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 11))) (.mul 3 (.v 18)))
private noncomputable def fr1654:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 19))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1655:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 20))) (.v 21))
private noncomputable def fr1656:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 14)) (.k 4))
private noncomputable def fr1657:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 20))) (.v 13))
private noncomputable def fr1658:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 16)))
private noncomputable def fr1659:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 19))) (.mul 2 (.v 12))) (.mul 2 (.v 20)))
private noncomputable def fr1660:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 19))) (.mul 4 (.v 17))) (.mul 2 (.v 21)))
private noncomputable def fr1661:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 10))) (.mul 4 (.v 9))) (.mul 2 (.v 19))) (.mul 21 (.v 17))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr1662:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 18))
private noncomputable def fr1663:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 12)) (.v 21)) (.v 20)) (.v 13))
private noncomputable def fr1664:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1665:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 14)) (.k 4))
private noncomputable def fr1666:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 10)) (.v 19)) (.v 12)) (.v 13))
private noncomputable def fr1667:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 11))) (.mul 2 (.v 21))) (.v 18))
private noncomputable def fr1668:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 3))
private noncomputable def fr1669:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 10))
private noncomputable def fr1670:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 7)) (.v 2)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr1671:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 21)))
private noncomputable def fr1672:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 16) (.mul 2 (.v 15)))))
private noncomputable def fr1673:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 2 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.v 11)) (.mul 8 (.v 14)))
private noncomputable def fr1674:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1675:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 9)) (.mul 5 (.v 1))) (.mul 28 (.v 17))) (.mul 6 (.v 2))) (.mul 12 (.v 13))) (.mul 6 (.v 18))) (.mul 87 (.v 10))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1676:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 22)) (.v 0)) (.v 23))
private noncomputable def fr1677:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 8))
private noncomputable def fr1678:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 3))
private noncomputable def fr1679:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 0)) (.v 23))
private noncomputable def fr1680:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 18))
private noncomputable def fr1681:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 5))
private noncomputable def fr1682:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 11)) (.v 10)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1683:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 7)) (.k 4))
private noncomputable def fr1684:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 21))
private noncomputable def fr1685:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 21))
private noncomputable def fr1686:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr1687:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 13))) (.mul 3 (.v 16)))
private noncomputable def fr1688:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 20))) (.mul 6 (.v 14))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 21))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr1689:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 8)) (.v 18))
private noncomputable def fr1690:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 13))) (.mul 2 (.v 16))) (.v 12))
private noncomputable def fr1691:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 13))) (.v 8))
private noncomputable def fr1692:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 20)) (.mul 2 (.v 18))) (.v 21))
private noncomputable def fr1693:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 4))) (.mul 3 (.v 0)))
private noncomputable def fr1694:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr1695:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 5))) (.mul 2 (.v 13)))
private noncomputable def fr1696:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 3))) (.mul 28 (.v 14))) (.mul 6 (.v 7))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 4))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 9))) (.mul 21 (.v 5))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1697:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 1)) (.v 6))
private noncomputable def fr1698:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 10)) (.v 13)) (.v 11)) (.v 21))
private noncomputable def fr1699:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 4))) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr1700:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 16))
private noncomputable def fr1701:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1702:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr1703:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 1)) (.k 4))
private noncomputable def fr1704:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.mul 2 (.v 6))) (.v 19))
private noncomputable def fr1705:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 12)) (.mul 15 (.v 3))) (.mul 93 (.v 14))) (.mul 22 (.v 7))) (.mul 27 (.v 15))) (.mul 13 (.v 8))) (.mul 22 (.v 16))) (.mul 299 (.v 4))) (.mul 48 (.v 17))) (.mul 48 (.v 18))) (.mul 5 (.v 19))) (.mul 8 (.v 9))) (.v 1)) (.mul 24 (.v 20)))
private noncomputable def fr1706:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 13)) (.v 14))
private noncomputable def fr1707:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 19))) (.mul 2 (.v 13))) (.mul 2 (.v 20)))
private noncomputable def fr1708:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 11))) (.mul 4 (.v 9))) (.mul 2 (.v 19))) (.mul 21 (.v 17))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fr1709:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 18))
private noncomputable def fr1710:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 13)) (.v 21)) (.v 20)) (.v 14))
private noncomputable def fr1711:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr1712:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 15)) (.k 4))
private noncomputable def fr1713:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 11)) (.v 19)) (.v 13)) (.v 14))
private noncomputable def fr1714:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 18))) (.v 9))
private noncomputable def fr1715:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 2)) (.v 3)) (.v 0)) (.v 4))
private noncomputable def fr1716:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr1717:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 7))) (.mul 3 (.v 13)))
private noncomputable def fr1718:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 12))) (.mul 28 (.v 17))) (.mul 6 (.v 11))) (.mul 12 (.v 9))) (.mul 6 (.v 18))) (.mul 87 (.v 7))) (.mul 9 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 10))) (.mul 2 (.v 19))) (.mul 21 (.v 14))) (.mul 4 (.v 3))) (.k 0)
private noncomputable def fr1719:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 5)) (.v 15))
private noncomputable def fr1720:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 8)) (.mul 4 (.v 13))) (.v 6))
private noncomputable def fr1721:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 18))
private noncomputable def fr1722:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.mul 2 (.v 7))) (.k 2))
private noncomputable def fr1723:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 20)) (.mul 4 (.v 0))) (.mul 3 (.v 13)))
private noncomputable def fr1724:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 5)) (.k 4))
private noncomputable def fr1725:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 20)) (.v 2)) (.v 19)) (.v 0)) (.v 4))
private noncomputable def fr1726:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 16)) (.mul 2 (.v 20))) (.mul 2 (.v 5))) (.mul 4 (.v 15)))
private noncomputable def fr1727:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 16))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1728:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 8)) (.v 13))
private noncomputable def fr1729:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 22))) (.v 9))
private noncomputable def fr1730:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr1731:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 3) (.v 8)))
private noncomputable def fr1732:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 14)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 13)))
private noncomputable def fr1733:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 16))
private noncomputable def fr1734:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 17)))
private noncomputable def fr1735:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 10))) (.mul 4 (.v 9))) (.mul 2 (.v 20))) (.mul 21 (.v 18))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr1736:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 16)) (.mul 4 (.v 17))) (.v 15))
private noncomputable def fr1737:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 14)) (.k 8))
private noncomputable def fr1738:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 10)) (.v 20)) (.v 12)) (.v 13))
private noncomputable def fr1739:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 14))) (.mul 4 (.v 19)))
private noncomputable def fr1740:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 8)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr1741:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 9)) (.v 10)) (.v 0)) (.v 11))
private noncomputable def fr1742:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 1))) (.mul 28 (.v 18))) (.mul 6 (.v 2))) (.mul 12 (.v 19))) (.mul 6 (.v 14))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr1743:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 9) (.v 10)) (.v 0)) (.v 21))
private noncomputable def fr1744:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 19))) (.v 3))
private noncomputable def fr1745:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.v 0)) (.v 21))
private noncomputable def fr1746:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 14))
private noncomputable def fr1747:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 17) (.mul 2 (.v 13))) (.v 23)) (.v 14)) (.v 22)) (.v 13)) (.k 2))
private noncomputable def fr1748:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 23)))
private noncomputable def fr1749:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 8)) (.k 8))
private noncomputable def fr1750:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 9)) (.v 4)) (.v 0)) (.v 11))
private noncomputable def fr1751:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 1))) (.mul 28 (.v 17))) (.mul 6 (.v 2))) (.mul 12 (.v 18))) (.mul 6 (.v 19))) (.mul 87 (.v 12))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 14))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr1752:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 18))) (.v 3))
private noncomputable def fr1753:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 22)))
private noncomputable def fr1754:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 20))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1755:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 0)) (.v 22))
private noncomputable def fr1756:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 19)) (.mul 4 (.v 23))) (.v 18))
private noncomputable def fr1757:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 22))
private noncomputable def fr1758:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 14))
private noncomputable def fr1759:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 1))) (.mul 28 (.v 18))) (.mul 6 (.v 2))) (.mul 12 (.v 19))) (.mul 6 (.v 20))) (.mul 87 (.v 13))) (.mul 9 (.v 7))) (.mul 8 (.v 9))) (.mul 4 (.v 21))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fr1760:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 13)) (.v 14)) (.mul 4 (.v 22))) (.v 12))
private noncomputable def fr1761:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 20))
private noncomputable def fr1762:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.mul 2 (.v 13))) (.k 2))
private noncomputable def fr1763:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 19)))
private noncomputable def fr1764:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 17)) (.mul 15 (.v 1))) (.mul 93 (.v 18))) (.mul 22 (.v 2))) (.mul 27 (.v 19))) (.mul 13 (.v 3))) (.mul 22 (.v 20))) (.mul 299 (.v 13))) (.mul 48 (.v 7))) (.mul 48 (.v 9))) (.mul 5 (.v 21))) (.mul 8 (.v 4))) (.v 8)) (.mul 24 (.v 10)))
private noncomputable def fr1765:FQ.R:=.le (.k 0) (.add (.neg (.v 19)) (.v 21))
private noncomputable def fr1766:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 3))) (.mul 3 (.v 9)))
private noncomputable def fr1767:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 7))) (.v 12)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1768:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 7))) (.mul 4 (.v 13))) (.mul 4 (.v 10))) (.mul 2 (.v 17)))
private noncomputable def fr1769:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 8))) (.mul 28 (.v 18))) (.mul 6 (.v 7))) (.mul 12 (.v 5))) (.mul 6 (.v 19))) (.mul 87 (.v 3))) (.mul 9 (.v 0))) (.mul 8 (.v 20))) (.mul 4 (.v 6))) (.mul 2 (.v 13))) (.mul 21 (.v 10))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1770:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 1)) (.v 11))
private noncomputable def fr1771:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 14)) (.v 17)) (.v 15)) (.v 22))
private noncomputable def fr1772:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 9))) (.v 2))
private noncomputable def fr1773:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 19))
private noncomputable def fr1774:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1775:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 1)) (.k 4))
private noncomputable def fr1776:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 12)) (.v 20)) (.v 13)) (.v 14)) (.v 22))
private noncomputable def fr1777:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 3))) (.mul 3 (.v 0)))
private noncomputable def fr1778:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 7))) (.v 11)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr1779:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 9))) (.mul 2 (.v 16)))
private noncomputable def fr1780:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 8))) (.mul 28 (.v 17))) (.mul 6 (.v 7))) (.mul 12 (.v 5))) (.mul 6 (.v 18))) (.mul 87 (.v 3))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 6))) (.mul 2 (.v 12))) (.mul 21 (.v 9))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1781:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 1)) (.v 10))
private noncomputable def fr1782:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 13)) (.v 16)) (.v 14)) (.v 22))
private noncomputable def fr1783:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 0))) (.v 2))
private noncomputable def fr1784:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 15)) (.v 7)) (.v 18)) (.mul 2 (.v 3)))
private noncomputable def fr1785:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 14))
private noncomputable def fr1786:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1787:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 1)) (.k 4))
private noncomputable def fr1788:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 11)) (.v 20)) (.v 12)) (.v 13)) (.v 22))
private noncomputable def fr1789:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 14))
private noncomputable def fr1790:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 17))) (.mul 2 (.v 0))) (.mul 2 (.v 18)))
private noncomputable def fr1791:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 17))) (.mul 4 (.v 15))) (.mul 2 (.v 19)))
private noncomputable def fr1792:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 20))) (.mul 4 (.v 10))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1793:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 12)) (.v 16))
private noncomputable def fr1794:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 0)) (.v 22)) (.v 23))
private noncomputable def fr1795:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 14)) (.mul 4 (.v 11))) (.v 13))
private noncomputable def fr1796:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 12)) (.mul 4 (.v 16))) (.v 23))
private noncomputable def fr1797:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 18))
private noncomputable def fr1798:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 12))
private noncomputable def fr1799:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 12)) (.k 4))
private noncomputable def fr1800:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 20)) (.v 17)) (.v 0)) (.v 22))
private noncomputable def fr1801:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 7)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr1802:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 16))
private noncomputable def fr1803:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 17))
private noncomputable def fr1804:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 12)))
private noncomputable def fr1805:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1806:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1807:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 20))) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1808:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 14)) (.v 22))
private noncomputable def fr1809:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 15)) (.v 19)) (.v 0)) (.v 23))
private noncomputable def fr1810:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 17)) (.mul 4 (.v 12))) (.v 16))
private noncomputable def fr1811:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 5)) (.v 7)) (.v 14)) (.mul 4 (.v 22))) (.v 24))
private noncomputable def fr1812:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 14))
private noncomputable def fr1813:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 14)) (.k 4))
private noncomputable def fr1814:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 7)) (.v 20)) (.v 13)) (.v 15)) (.v 23))
private noncomputable def fr1815:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 17))
private noncomputable def fr1816:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 11))) (.mul 4 (.v 9))) (.mul 2 (.v 20))) (.mul 21 (.v 18))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fr1817:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 19))
private noncomputable def fr1818:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 17)) (.mul 4 (.v 10))) (.v 16))
private noncomputable def fr1819:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 15)) (.k 4))
private noncomputable def fr1820:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 11)) (.v 20)) (.v 13)) (.v 14))
private noncomputable def fr1821:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 20)) (.mul 2 (.add (.v 12) (.mul 2 (.v 11)))))
private noncomputable def fr1822:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 15)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr1823:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 14)))
private noncomputable def fr1824:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr1825:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr1826:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 5))
private noncomputable def fr1827:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 4))) (.mul 3 (.v 8)))
private noncomputable def fr1828:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 0))) (.v 8))
private noncomputable def fr1829:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 2 (.v 10))) (.mul 2 (.v 4))) (.mul 4 (.v 12))) (.mul 2 (.v 5))) (.v 8)) (.mul 8 (.v 13)))
private noncomputable def fr1830:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 7))) (.mul 28 (.v 15))) (.mul 6 (.v 6))) (.mul 12 (.v 11))) (.mul 6 (.v 16))) (.mul 87 (.v 4))) (.mul 9 (.v 1))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 12))) (.mul 21 (.v 9))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1831:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 2)) (.v 13))
private noncomputable def fr1832:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 19)) (.v 0)) (.v 20))
private noncomputable def fr1833:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.v 5)) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr1834:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 0)) (.v 20))
private noncomputable def fr1835:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 16))
private noncomputable def fr1836:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 4))) (.v 2))
private noncomputable def fr1837:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 0))) (.v 8)) (.v 4)) (.v 6)) (.mul 2 (.v 12)))
private noncomputable def fr1838:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 2)) (.k 4))
private noncomputable def fr1839:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 14)) (.mul 2 (.v 10))) (.mul 2 (.v 2))) (.mul 4 (.v 13)))
private noncomputable def fr1840:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 10))
private noncomputable def fr1841:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 18))
private noncomputable def fr1842:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 11)) (.mul 5 (.v 7))) (.mul 28 (.v 12))) (.mul 6 (.v 6))) (.mul 12 (.v 13))) (.mul 6 (.v 14))) (.mul 87 (.v 4))) (.mul 9 (.v 1))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 21 (.v 9))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1843:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 2)) (.v 19))
private noncomputable def fr1844:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 18)) (.v 0)) (.v 20))
private noncomputable def fr1845:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 20))
private noncomputable def fr1846:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 14))
private noncomputable def fr1847:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 4))) (.v 2))
private noncomputable def fr1848:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 13)))
private noncomputable def fr1849:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 0))) (.v 8)) (.v 4)) (.v 6)) (.mul 2 (.v 17)))
private noncomputable def fr1850:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 2)) (.k 4))
private noncomputable def fr1851:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 19))) (.v 16))
private noncomputable def fr1852:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 16))
private noncomputable def fr1853:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 13))) (.v 16)) (.mul 8 (.v 17)))
private noncomputable def fr1854:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 17))
private noncomputable def fr1855:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 13)) (.mul 4 (.v 16))) (.v 12))
private noncomputable def fr1856:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 11))
private noncomputable def fr1857:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.mul 2 (.v 5))) (.k 1))
private noncomputable def fr1858:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 15) (.v 17)))
private noncomputable def fr1859:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 11)) (.k 4))
private noncomputable def fr1860:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 11))) (.mul 4 (.v 17)))
private noncomputable def fr1861:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 17))) (.v 10))
private noncomputable def fr1862:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 2 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.v 14)) (.mul 8 (.v 15)))
private noncomputable def fr1863:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 1))) (.mul 28 (.v 17))) (.mul 6 (.v 2))) (.mul 12 (.v 13))) (.mul 6 (.v 18))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1864:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 21)) (.v 0)) (.v 22))
private noncomputable def fr1865:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 14))) (.v 9))
private noncomputable def fr1866:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 0)) (.v 22))
private noncomputable def fr1867:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr1868:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 14)) (.v 10)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1869:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 8)) (.k 4))
private noncomputable def fr1870:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 15))) (.v 20))
private noncomputable def fr1871:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 3))
private noncomputable def fr1872:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 20))
private noncomputable def fr1873:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 1))) (.mul 28 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 16))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1874:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 20)) (.v 0)) (.v 21))
private noncomputable def fr1875:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 16))) (.v 3))
private noncomputable def fr1876:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 0)) (.v 21))
private noncomputable def fr1877:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 17))
private noncomputable def fr1878:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.v 13)) (.k 1))
private noncomputable def fr1879:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 22)) (.v 10)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1880:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 18))
private noncomputable def fr1881:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 14)) (.v 11)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr1882:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 15)) (.k 4))
private noncomputable def fr1883:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 21))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 15)) (.mul 24 (.v 22)))
private noncomputable def fr1884:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 17))) (.v 14)) (.mul 8 (.v 19)))
private noncomputable def fr1885:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 20))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 15)) (.mul 24 (.v 21)))
private noncomputable def fr1886:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.v 11))
private noncomputable def fr1887:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.v 11)) (.mul 8 (.v 17)))
private noncomputable def fr1888:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 16))) (.v 11))
private noncomputable def fr1889:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1890:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 16)) (.v 13))
private noncomputable def fr1891:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 22)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr1892:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 22)))
private noncomputable def fr1893:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 18)) (.v 16)) (.v 0)) (.v 20))
private noncomputable def fr1894:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 10)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 3))
private noncomputable def fr1895:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 8))) (.mul 28 (.v 12))) (.mul 6 (.v 10))) (.mul 12 (.v 5))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 13))) (.mul 8 (.v 14))) (.mul 4 (.v 6))) (.mul 2 (.v 11))) (.mul 21 (.v 9))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1896:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 11)) (.v 7))
private noncomputable def fr1897:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 15)) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr1898:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 19))
private noncomputable def fr1899:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 20)) (.v 21)) (.mul 4 (.v 22))) (.v 18))
private noncomputable def fr1900:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 21))
private noncomputable def fr1901:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr1902:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 20)) (.v 14)) (.v 11)) (.v 16)) (.v 17))
private noncomputable def fr1903:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 22))) (.v 6))
private noncomputable def fr1904:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 4)) (.v 19))
private noncomputable def fr1905:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1906:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1907:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 16)) (.v 22)) (.v 23))
private noncomputable def fr1908:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 24))
private noncomputable def fr1909:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 25)) (.mul 4 (.v 13))) (.v 23))
private noncomputable def fr1910:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 17))
private noncomputable def fr1911:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 25))
private noncomputable def fr1912:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 3))
private noncomputable def fr1913:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr1914:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 24))
private noncomputable def fr1915:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1916:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 12))
private noncomputable def fr1917:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr1918:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1919:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr1920:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 17)) (.v 19)) (.v 20))
private noncomputable def fr1921:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 11)) (.v 22))
private noncomputable def fr1922:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 12))) (.mul 2 (.v 17)))
private noncomputable def fr1923:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1924:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 15)) (.v 20)) (.v 21))
private noncomputable def fr1925:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 22))) (.v 23))
private noncomputable def fr1926:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 24)) (.mul 4 (.v 25))) (.v 21))
private noncomputable def fr1927:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 24))
private noncomputable def fr1928:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 14)) (.v 15)) (.v 20))
private noncomputable def fr1929:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 25))) (.v 9))
private noncomputable def fr1930:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 23))
private noncomputable def fr1931:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 16))
private noncomputable def fr1932:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 11)) (.v 17))
private noncomputable def fr1933:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.v 16)) (.mul 8 (.v 18)))
private noncomputable def fr1934:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.v 16))
private noncomputable def fr1935:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1936:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 21)) (.v 18))
private noncomputable def fr1937:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 0)) (.v 6)) (.v 22))
private noncomputable def fr1938:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 0)) (.v 23))
private noncomputable def fr1939:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 21)) (.mul 4 (.v 18))) (.v 22))
private noncomputable def fr1940:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 21)))
private noncomputable def fr1941:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 19))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 23)))
private noncomputable def fr1942:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 19)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr1943:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 21))) (.mul 4 (.v 18)))
private noncomputable def fr1944:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 18))) (.v 13))
private noncomputable def fr1945:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1946:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 6)))
private noncomputable def fr1947:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 5))) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 12 (.v 3))) (.mul 6 (.v 0))) (.mul 87 (.v 1))) (.mul 9 (.v 11))) (.mul 8 (.v 12))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.mul 21 (.v 7))) (.mul 4 (.v 14))) (.k 0)
private noncomputable def fr1948:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 16))
private noncomputable def fr1949:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 12) (.v 14)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr1950:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 1))) (.mul 2 (.v 6))) (.v 20))
private noncomputable def fr1951:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 21)) (.v 15)) (.mul 4 (.v 16))) (.v 19))
private noncomputable def fr1952:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 1))) (.v 15))
private noncomputable def fr1953:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 15)))
private noncomputable def fr1954:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 21)) (.v 12)) (.v 13)) (.v 17)) (.v 18))
private noncomputable def fr1955:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 16))) (.v 4))
private noncomputable def fr1956:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 2)) (.v 20))
private noncomputable def fr1957:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.v 13))
private noncomputable def fr1958:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 15))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 12))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1959:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 13))) (.v 21))
private noncomputable def fr1960:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 9)) (.v 15))
private noncomputable def fr1961:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr1962:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 1))) (.mul 28 (.v 17))) (.mul 6 (.v 2))) (.mul 12 (.v 18))) (.mul 6 (.v 7))) (.mul 87 (.v 9))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 4))) (.mul 21 (.v 13))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1963:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 4)) (.v 12))
private noncomputable def fr1964:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 20)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr1965:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 22)) (.v 0)) (.v 6)) (.v 23))
private noncomputable def fr1966:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 9))) (.mul 2 (.v 10))) (.v 24))
private noncomputable def fr1967:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 0)) (.v 25))
private noncomputable def fr1968:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 26)) (.mul 4 (.v 14))) (.v 23))
private noncomputable def fr1969:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 3))) (.mul 2 (.v 20))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 25)))
private noncomputable def fr1970:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.mul 2 (.v 14))) (.v 21))
private noncomputable def fr1971:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 11)) (.v 24))
private noncomputable def fr1972:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 8)) (.mul 15 (.v 1))) (.mul 93 (.v 17))) (.mul 22 (.v 2))) (.mul 27 (.v 18))) (.mul 13 (.v 3))) (.mul 22 (.v 7))) (.mul 299 (.v 9))) (.mul 48 (.v 19))) (.mul 48 (.v 20))) (.mul 5 (.v 21))) (.mul 8 (.v 4))) (.v 26)) (.mul 24 (.v 22)))
private noncomputable def fr1973:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 10))
private noncomputable def fr1974:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 2 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.v 10)) (.mul 8 (.v 13)))
private noncomputable def fr1975:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 1))) (.mul 28 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 14))) (.mul 6 (.v 7))) (.mul 87 (.v 9))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1976:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 20)) (.v 13))
private noncomputable def fr1977:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 17)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr1978:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 0)) (.v 21))
private noncomputable def fr1979:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 7))
private noncomputable def fr1980:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 9))) (.v 20))
private noncomputable def fr1981:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 20)))
private noncomputable def fr1982:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 3))) (.mul 2 (.v 17))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 21)))
private noncomputable def fr1983:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr1984:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 8)) (.mul 15 (.v 1))) (.mul 93 (.v 15))) (.mul 22 (.v 2))) (.mul 27 (.v 14))) (.mul 13 (.v 3))) (.mul 22 (.v 7))) (.mul 299 (.v 9))) (.mul 48 (.v 16))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 4))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr1985:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 14))
private noncomputable def fr1986:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.v 14)) (.mul 8 (.v 19)))
private noncomputable def fr1987:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 17))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1988:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 11))) (.mul 2 (.v 14))) (.v 23))
private noncomputable def fr1989:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 24)))
private noncomputable def fr1990:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 20))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 22)))
private noncomputable def fr1991:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 24))) (.mul 4 (.v 19)))
private noncomputable def fr1992:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 15)) (.v 23))
private noncomputable def fr1993:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 11)) (.v 19))
private noncomputable def fr1994:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 17))) (.v 16)) (.mul 8 (.v 20)))
private noncomputable def fr1995:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 18))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1996:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 21)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr1997:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 11))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr1998:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 21))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 23)))
private noncomputable def fr1999:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr2000:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr2001:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 10))) (.v 3))
private noncomputable def fr2002:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 9)) (.mul 4 (.v 12))) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr2003:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 4 (.v 8))) (.mul 2 (.v 14)))
private noncomputable def fr2004:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 7))) (.mul 28 (.v 15))) (.mul 6 (.v 11))) (.mul 12 (.v 4))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 5))) (.mul 2 (.v 12))) (.mul 21 (.v 8))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2005:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 12)) (.v 6))
private noncomputable def fr2006:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 10)) (.v 19))
private noncomputable def fr2007:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 10)) (.v 19))
private noncomputable def fr2008:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 13))
private noncomputable def fr2009:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.v 4))
private noncomputable def fr2010:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr2011:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 6))
private noncomputable def fr2012:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr2013:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 7))
private noncomputable def fr2014:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 20)) (.v 11)) (.v 21))
private noncomputable def fr2015:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 22))
private noncomputable def fr2016:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 11)) (.v 21))
private noncomputable def fr2017:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 23))
private noncomputable def fr2018:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 23))) (.v 19))
private noncomputable def fr2019:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 3)) (.v 22))
private noncomputable def fr2020:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 22))
private noncomputable def fr2021:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 12))
private noncomputable def fr2022:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 16)) (.v 13))
private noncomputable def fr2023:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 17)) (.v 19)) (.v 0)) (.v 1))
private noncomputable def fr2024:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 14))) (.v 22))
private noncomputable def fr2025:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 17)) (.v 23))
private noncomputable def fr2026:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 24))
private noncomputable def fr2027:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 23)))
private noncomputable def fr2028:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 24))) (.v 11))
private noncomputable def fr2029:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 12)) (.v 22))
private noncomputable def fr2030:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.v 15)) (.mul 8 (.v 16)))
private noncomputable def fr2031:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 21)) (.v 16))
private noncomputable def fr2032:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 19)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr2033:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 21)) (.mul 4 (.v 16))) (.v 22))
private noncomputable def fr2034:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 16))
private noncomputable def fr2035:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 21)) (.mul 24 (.v 20)))
private noncomputable def fr2036:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr2037:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 18)) (.v 19))
private noncomputable def fr2038:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 11))) (.v 20))
private noncomputable def fr2039:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 18)) (.v 19))
private noncomputable def fr2040:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 10)) (.v 20))
private noncomputable def fr2041:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 16) (.mul 2 (.v 14)))))
private noncomputable def fr2042:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 13)))
private noncomputable def fr2043:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 9))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.v 13)) (.mul 8 (.v 15)))
private noncomputable def fr2044:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 16))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr2045:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2046:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 21)) (.v 15))
private noncomputable def fr2047:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 16)) (.v 17)) (.v 1))
private noncomputable def fr2048:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 17)) (.v 23))
private noncomputable def fr2049:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 5)) (.v 7)) (.v 21)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr2050:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 21))
private noncomputable def fr2051:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 23)))
private noncomputable def fr2052:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 5 (.v 4))) (.v 5)) (.v 6)) (.mul 2 (.v 7))) (.v 8)) (.mul 16 (.v 9))) (.mul 4 (.v 10))) (.v 11)) (.v 16)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr2053:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr2054:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr2055:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 4)) (.v 12))
private noncomputable def fr2056:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 10))) (.v 11)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr2057:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr2058:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 8))) (.mul 28 (.v 17))) (.mul 6 (.v 10))) (.mul 12 (.v 18))) (.mul 6 (.v 2))) (.mul 87 (.v 4))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 13))) (.mul 21 (.v 15))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr2059:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 13)) (.v 7))
private noncomputable def fr2060:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 20)) (.v 13)) (.v 14)) (.v 1))
private noncomputable def fr2061:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 4))) (.mul 2 (.v 5))) (.v 23))
private noncomputable def fr2062:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 14)) (.v 24))
private noncomputable def fr2063:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 0))
private noncomputable def fr2064:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 20))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 24)))
private noncomputable def fr2065:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 25))) (.mul 4 (.v 9)))
private noncomputable def fr2066:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.mul 2 (.v 9))) (.v 21))
private noncomputable def fr2067:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 6)) (.v 23))
private noncomputable def fr2068:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 3)) (.mul 15 (.v 8))) (.mul 93 (.v 17))) (.mul 22 (.v 10))) (.mul 27 (.v 18))) (.mul 13 (.v 11))) (.mul 22 (.v 2))) (.mul 299 (.v 4))) (.mul 48 (.v 19))) (.mul 48 (.v 20))) (.mul 5 (.v 21))) (.mul 8 (.v 13))) (.v 25)) (.mul 24 (.v 22)))
private noncomputable def fr2069:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 3))) (.mul 3 (.v 6)))
private noncomputable def fr2070:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 3))) (.mul 4 (.v 12))) (.mul 2 (.v 4))) (.v 6)) (.mul 8 (.v 8)))
private noncomputable def fr2071:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 13) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr2072:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 5))) (.mul 28 (.v 15))) (.mul 6 (.v 9))) (.mul 12 (.v 10))) (.mul 6 (.v 2))) (.mul 87 (.v 3))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 12))) (.mul 21 (.v 7))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2073:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 20)) (.v 8))
private noncomputable def fr2074:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 11)) (.v 17)) (.v 12)) (.v 21)) (.v 1))
private noncomputable def fr2075:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 21)) (.v 23))
private noncomputable def fr2076:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 9)) (.v 11)) (.v 20)) (.mul 4 (.v 8))) (.v 22))
private noncomputable def fr2077:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 0))
private noncomputable def fr2078:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 3))) (.v 20))
private noncomputable def fr2079:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 20)))
private noncomputable def fr2080:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 13)) (.mul 2 (.v 11))) (.mul 2 (.v 17))) (.mul 2 (.v 12))) (.mul 2 (.v 21))) (.mul 2 (.v 23)))
private noncomputable def fr2081:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 10)) (.mul 2 (.v 8))) (.v 18))
private noncomputable def fr2082:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 13)) (.mul 15 (.v 5))) (.mul 93 (.v 15))) (.mul 22 (.v 9))) (.mul 27 (.v 10))) (.mul 13 (.v 11))) (.mul 22 (.v 2))) (.mul 299 (.v 3))) (.mul 48 (.v 16))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 12))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2083:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 4))) (.v 2)) (.v 8))
private noncomputable def fr2084:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr2085:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 10)))
private noncomputable def fr2086:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 0)) (.v 4))
private noncomputable def fr2087:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 0))) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr2088:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 0))) (.v 10))
private noncomputable def fr2089:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.mul 2 (.v 8))) (.k 1))
private noncomputable def fr2090:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 11) (.v 10)))
private noncomputable def fr2091:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 5)) (.v 12))
private noncomputable def fr2092:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 3))) (.mul 2 (.v 10))) (.mul 4 (.v 12)))
private noncomputable def fr2093:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 1)) (.v 7))
private noncomputable def fr2094:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 17))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2095:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 16)) (.v 12))
private noncomputable def fr2096:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 19))
private noncomputable def fr2097:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 20))) (.mul 4 (.v 13)))
private noncomputable def fr2098:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 19))
private noncomputable def fr2099:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 20)) (.mul 24 (.v 18)))
private noncomputable def fr2100:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 11))) (.mul 3 (.v 14)))
private noncomputable def fr2101:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.v 14)) (.mul 8 (.v 16)))
private noncomputable def fr2102:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 18))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2103:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 0)) (.v 22))
private noncomputable def fr2104:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 20)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr2105:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 17))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 22)))
private noncomputable def fr2106:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 17))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2107:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 16))) (.mul 2 (.v 11))) (.v 13)) (.mul 8 (.v 17)))
private noncomputable def fr2108:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 20)))
private noncomputable def fr2109:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 10))
private noncomputable def fr2110:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 14))) (.mul 2 (.v 13))) (.mul 2 (.v 15)))
private noncomputable def fr2111:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr2112:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 13)) (.v 19))
private noncomputable def fr2113:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 15))
private noncomputable def fr2114:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 17))) (.mul 2 (.v 14))) (.mul 2 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr2115:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 15)) (.v 21))
private noncomputable def fr2116:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 21)))
private noncomputable def fr2117:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 23))) (.mul 4 (.v 24)))
private noncomputable def fr2118:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 24))) (.v 9))
private noncomputable def fr2119:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 22))
private noncomputable def fr2120:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr2121:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 23))) (.mul 4 (.v 13)))
private noncomputable def fr2122:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr2123:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 20))) (.mul 5 (.v 9))) (.mul 8 (.v 15))) (.v 23)) (.mul 24 (.v 21)))
private noncomputable def fr2124:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.v 17)) (.mul 8 (.v 16)))
private noncomputable def fr2125:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 17))
private noncomputable def fr2126:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2127:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 4)) (.v 21))
private noncomputable def fr2128:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 17)))
private noncomputable def fr2129:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 20)))
private noncomputable def fr2130:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr2131:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 18))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2132:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 15))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr2133:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 19))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2134:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 11))) (.v 23))
private noncomputable def fr2135:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 24)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr2136:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 11)) (.v 8)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr2137:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 19)) (.v 15)) (.v 0)) (.v 21))
private noncomputable def fr2138:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 12)) (.v 23))
private noncomputable def fr2139:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 15)) (.v 21)) (.v 22))
private noncomputable def fr2140:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 15)) (.v 23))
private noncomputable def fr2141:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 25)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr2142:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 15))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr2143:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 23)))
private noncomputable def fr2144:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 11)) (.v 24))
private noncomputable def fr2145:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 25)) (.mul 24 (.v 20)))
private noncomputable def fr2146:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr2147:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr2148:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 11))) (.mul 2 (.v 17)))
private noncomputable def fr2149:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 13))
private noncomputable def fr2150:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2151:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 20)) (.v 14))
private noncomputable def fr2152:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 12)) (.v 21))
private noncomputable def fr2153:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 13))) (.v 22))
private noncomputable def fr2154:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 20))
private noncomputable def fr2155:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 20)))
private noncomputable def fr2156:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 15))) (.mul 2 (.v 12))) (.mul 2 (.v 21)))
private noncomputable def fr2157:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.v 11)) (.mul 8 (.v 16)))
private noncomputable def fr2158:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 17))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2159:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 0)) (.v 19))
private noncomputable def fr2160:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 8))) (.mul 2 (.v 11))) (.v 20))
private noncomputable def fr2161:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 21)))
private noncomputable def fr2162:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.mul 2 (.v 19)))
private noncomputable def fr2163:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 21))) (.mul 4 (.v 16)))
private noncomputable def fr2164:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 16))) (.v 10))
private noncomputable def fr2165:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 12)) (.v 20))
private noncomputable def fr2166:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 13))
private noncomputable def fr2167:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 11)) (.v 8)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr2168:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.mul 2 (.v 18))) (.mul 2 (.v 14))) (.mul 2 (.v 0))) (.mul 2 (.v 20)))
private noncomputable def fr2169:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 22))) (.mul 4 (.v 23)))
private noncomputable def fr2170:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 12)) (.v 21))
private noncomputable def fr2171:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 14)) (.v 20))
private noncomputable def fr2172:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 13)))
private noncomputable def fr2173:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 20)))
private noncomputable def fr2174:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 22))) (.mul 4 (.v 23)))
private noncomputable def fr2175:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 23))) (.v 9))
private noncomputable def fr2176:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr2177:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 10))) (.v 15)) (.mul 8 (.v 12)))
private noncomputable def fr2178:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 11))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2179:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 12))
private noncomputable def fr2180:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 13)) (.v 19))
private noncomputable def fr2181:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr2182:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 18))
private noncomputable def fr2183:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 13))) (.v 15)) (.v 7)) (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr2184:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 18)))
private noncomputable def fr2185:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 2 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr2186:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr2187:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 16))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr2188:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 11))) (.v 12)) (.mul 4 (.v 13))) (.mul 2 (.v 0))) (.mul 2 (.v 14)))
private noncomputable def fr2189:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 11))) (.mul 4 (.v 13))) (.mul 4 (.v 9))) (.mul 2 (.v 15)))
private noncomputable def fr2190:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 8))) (.mul 28 (.v 16))) (.mul 6 (.v 11))) (.mul 12 (.v 17))) (.mul 6 (.v 2))) (.mul 87 (.v 4))) (.mul 9 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 13))) (.mul 21 (.v 9))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2191:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 13)) (.v 7))
private noncomputable def fr2192:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 4))) (.mul 2 (.v 5))) (.v 22))
private noncomputable def fr2193:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 14))
private noncomputable def fr2194:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 4))) (.v 23))
private noncomputable def fr2195:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 12) (.mul 2 (.v 0))) (.v 5)) (.v 4)) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr2196:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 12))) (.mul 2 (.v 18))) (.mul 2 (.v 13))) (.mul 2 (.v 0))) (.mul 2 (.v 21)))
private noncomputable def fr2197:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 3)) (.mul 2 (.v 12))) (.mul 2 (.v 23))) (.mul 4 (.v 10)))
private noncomputable def fr2198:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 17)) (.mul 2 (.v 10))) (.v 19))
private noncomputable def fr2199:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 6)) (.v 22))
private noncomputable def fr2200:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 3)) (.mul 15 (.v 8))) (.mul 93 (.v 16))) (.mul 22 (.v 11))) (.mul 27 (.v 17))) (.mul 13 (.v 12))) (.mul 22 (.v 2))) (.mul 299 (.v 4))) (.mul 48 (.v 1))) (.mul 48 (.v 18))) (.mul 5 (.v 19))) (.mul 8 (.v 13))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr2201:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 22))) (.mul 4 (.v 13)))
private noncomputable def fr2202:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 22)) (.mul 24 (.v 20)))
private noncomputable def fr2203:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr2204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr2205:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr2206:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 17))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr2207:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 23))) (.mul 4 (.v 14)))
private noncomputable def fr2208:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 14))) (.v 9))
private noncomputable def fr2209:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 22))
private noncomputable def fr2210:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 20))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 23)) (.mul 24 (.v 21)))
private noncomputable def fr2211:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 15))) (.v 14)) (.mul 8 (.v 17)))
private noncomputable def fr2212:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2213:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 17))
private noncomputable def fr2214:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr2215:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 4 (.v 17)))
private noncomputable def fr2216:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 17))) (.v 13))
private noncomputable def fr2217:FQ.R:=.le (.k 0) (.add (.v 13) (.v 14))
private noncomputable def fr2218:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 11))
private noncomputable def fr2219:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.v 11)) (.mul 8 (.v 17)))
private noncomputable def fr2220:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 4))) (.v 11))
private noncomputable def fr2221:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 1))) (.mul 28 (.v 18))) (.mul 6 (.v 2))) (.mul 12 (.v 13))) (.mul 6 (.v 9))) (.mul 87 (.v 8))) (.mul 9 (.v 7))) (.mul 8 (.v 19))) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 21 (.v 16))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2222:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 4)) (.v 15))
private noncomputable def fr2223:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 0)) (.v 6)) (.v 21))
private noncomputable def fr2224:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 12)) (.mul 4 (.v 11))) (.v 22))
private noncomputable def fr2225:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 24)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr2226:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 8))) (.v 24))
private noncomputable def fr2227:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 3))) (.mul 2 (.v 19))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 23)))
private noncomputable def fr2228:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 12)) (.v 22))
private noncomputable def fr2229:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 11)) (.v 21))
private noncomputable def fr2230:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.v 14))
private noncomputable def fr2231:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 22))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 19))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr2232:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 18))
private noncomputable def fr2233:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 22)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr2234:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 22) (.v 23)) (.v 0)) (.v 6)) (.v 24))
private noncomputable def fr2235:FQ.R:=.le (.k 0) (.sub (.add (.v 22) (.v 0)) (.v 25))
private noncomputable def fr2236:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 15)) (.mul 4 (.v 20))) (.v 24))
private noncomputable def fr2237:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 22))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 25)))
private noncomputable def fr2238:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 17)) (.v 16))
private noncomputable def fr2239:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 23) (.mul 2 (.v 22)))))
private noncomputable def fr2240:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.v 14)) (.mul 8 (.v 17)))
private noncomputable def fr2241:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2242:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 3)) (.v 18)) (.v 4)) (.v 0)) (.v 6))
private noncomputable def fr2243:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 0)) (.v 6)) (.v 21))
private noncomputable def fr2244:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 15)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr2245:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 0)) (.v 23))
private noncomputable def fr2246:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 20)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr2247:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 18))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 23)))
private noncomputable def fr2248:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 15)) (.v 22))
private noncomputable def fr2249:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 18))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2250:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.v 11)) (.mul 8 (.v 15)))
private noncomputable def fr2251:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 17))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2252:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr2253:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 12)) (.mul 4 (.v 11))) (.v 21))
private noncomputable def fr2254:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 22)) (.mul 4 (.v 15))) (.v 20))
private noncomputable def fr2255:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 17)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr2256:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 12)) (.v 21))
private noncomputable def fr2257:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr2258:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 16))) (.v 12))
private noncomputable def fr2259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 17))) (.mul 4 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr2260:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2261:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 17)) (.v 14))
private noncomputable def fr2262:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 17)) (.v 16)) (.v 1))
private noncomputable def fr2263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 13)) (.mul 4 (.v 12))) (.v 22))
private noncomputable def fr2264:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 2 (.v 16))) (.mul 2 (.v 21)))
private noncomputable def fr2265:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 13)) (.v 22))
private noncomputable def fr2266:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.v 10))
private noncomputable def fr2267:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 13)) (.mul 4 (.v 10))) (.v 12))
private noncomputable def fr2269:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 11)) (.mul 4 (.v 16))) (.v 22))
private noncomputable def fr2270:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 17)) (.v 20)) (.v 21))
private noncomputable def fr2271:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 13)) (.v 12))
private noncomputable def fr2272:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr2273:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 12))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2274:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 14))
private noncomputable def fr2275:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 13)) (.v 19))
private noncomputable def fr2276:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr2277:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 20))
private noncomputable def fr2278:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr2279:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 11))) (.mul 3 (.v 16)))
private noncomputable def fr2280:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 22)) (.mul 4 (.v 18))) (.v 21))
private noncomputable def fr2281:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 4) (.v 22)))
private noncomputable def fr2282:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 22))) (.mul 4 (.v 18)))
private noncomputable def fr2283:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 4 (.v 14))) (.mul 2 (.v 11))) (.v 12)) (.mul 8 (.v 15)))
private noncomputable def fr2284:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 16))) (.mul 4 (.v 10))) (.mul 2 (.v 14))) (.mul 21 (.v 13))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2285:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 18)) (.v 15))
private noncomputable def fr2286:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 18))) (.mul 4 (.v 15)))
private noncomputable def fr2287:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 5 (.v 3))) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.mul 16 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 14)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr2288:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 9)) (.v 14))
private noncomputable def fr2289:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 3))) (.mul 2 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.v 10)) (.mul 8 (.v 16)))
private noncomputable def fr2290:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 1))) (.mul 28 (.v 17))) (.mul 6 (.v 2))) (.mul 12 (.v 15))) (.mul 6 (.v 7))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr2291:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 11)) (.mul 4 (.v 10))) (.v 22))
private noncomputable def fr2292:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 9))) (.v 24))
private noncomputable def fr2293:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 9))) (.k 2))
private noncomputable def fr2294:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 3))) (.mul 2 (.v 19))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 23)))
private noncomputable def fr2295:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 8)) (.mul 2 (.v 3))) (.mul 2 (.v 24))) (.mul 4 (.v 16)))
private noncomputable def fr2296:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 11)) (.v 22))
private noncomputable def fr2297:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 8)) (.mul 15 (.v 1))) (.mul 93 (.v 17))) (.mul 22 (.v 2))) (.mul 27 (.v 15))) (.mul 13 (.v 3))) (.mul 22 (.v 7))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 4))) (.v 24)) (.mul 24 (.v 21)))
private noncomputable def fr2298:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 15)) (.v 3))
private noncomputable def fr2299:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 20))
private noncomputable def fr2300:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 15)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr2301:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 20)) (.mul 4 (.v 17))) (.v 22))
private noncomputable def fr2302:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 15)) (.v 21))
private noncomputable def fr2303:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 22))
private noncomputable def fr2304:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 1))) (.mul 93 (.v 8))) (.mul 22 (.v 2))) (.mul 27 (.v 9))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 4))) (.v 22)) (.mul 24 (.v 20)))
private noncomputable def fr2305:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.v 17))
private noncomputable def fr2306:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2307:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 14)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr2308:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 20)) (.mul 4 (.v 16))) (.v 22))
private noncomputable def fr2309:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 17)))
private noncomputable def fr2310:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 14)) (.v 21))
private noncomputable def fr2311:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 15))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2312:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 18))
private noncomputable def fr2313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 12)) (.mul 4 (.v 11))) (.v 19))
private noncomputable def fr2314:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 18)))
private noncomputable def fr2315:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 12)) (.v 19))
private noncomputable def fr2316:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 4))
private noncomputable def fr2317:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr2318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 4 (.v 4))) (.v 8))
private noncomputable def fr2319:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 10)) (.v 3)) (.v 6)) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr2320:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 11)))
private noncomputable def fr2321:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 4)) (.v 1)) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def fr2322:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 7))
private noncomputable def fr2323:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 7))) (.v 13))
private noncomputable def fr2324:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 2)) (.v 8))
private noncomputable def fr2325:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 13))
private noncomputable def fr2326:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.mul 2 (.v 11))) (.v 10)) (.mul 8 (.v 14)))
private noncomputable def fr2327:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.v 10))
private noncomputable def fr2328:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2329:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr2330:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 20))) (.mul 4 (.v 14)))
private noncomputable def fr2331:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 20)) (.mul 24 (.v 18)))
private noncomputable def fr2332:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 11))) (.v 10)) (.mul 8 (.v 17)))
private noncomputable def fr2333:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr2334:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2335:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 17))
private noncomputable def fr2336:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 0)))
private noncomputable def fr2337:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 9))) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.v 17)) (.mul 8 (.v 14)))
private noncomputable def fr2338:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr2339:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2340:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 21)) (.v 14))
private noncomputable def fr2341:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 15)) (.v 16)) (.v 1))
private noncomputable def fr2342:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 22))
private noncomputable def fr2343:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 12)) (.mul 4 (.v 17))) (.v 23))
private noncomputable def fr2344:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 16)) (.v 22))
private noncomputable def fr2345:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 14))) (.v 11))
private noncomputable def fr2346:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 15))) (.v 14)) (.mul 8 (.v 18)))
private noncomputable def fr2347:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.k 1))
private noncomputable def fr2348:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 22))) (.mul 4 (.v 18)))
private noncomputable def fr2349:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 15)) (.v 21))
private noncomputable def fr2350:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 22)) (.mul 24 (.v 20)))
private noncomputable def fr2351:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.v 15)) (.mul 8 (.v 17)))
private noncomputable def fr2352:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 13))
private noncomputable def fr2353:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 10))) (.mul 3 (.v 13)))
private noncomputable def fr2354:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 0))) (.v 13))
private noncomputable def fr2355:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 8)) (.mul 4 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr2356:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 6))) (.mul 4 (.v 16))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr2357:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 4))) (.mul 28 (.v 5))) (.mul 6 (.v 6))) (.mul 12 (.v 7))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 11))) (.mul 8 (.v 18))) (.mul 4 (.v 12))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2358:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 6) (.v 8)) (.v 18)) (.v 16)) (.v 0)) (.v 2))
private noncomputable def fr2359:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 9))
private noncomputable def fr2360:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 1))
private noncomputable def fr2361:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.k 0))
private noncomputable def fr2362:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 3)) (.mul 2 (.v 8))) (.mul 2 (.v 20))) (.mul 4 (.v 15)))
private noncomputable def fr2363:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 3)) (.mul 15 (.v 4))) (.mul 93 (.v 5))) (.mul 22 (.v 6))) (.mul 27 (.v 7))) (.mul 13 (.v 8))) (.mul 22 (.v 9))) (.mul 299 (.v 10))) (.mul 48 (.v 11))) (.mul 48 (.v 18))) (.mul 5 (.v 12))) (.mul 8 (.v 16))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2364:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 8))
private noncomputable def fr2365:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 12)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr2366:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 11))) (.mul 3 (.v 15)))
private noncomputable def fr2367:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 16))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2368:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 14))
private noncomputable def fr2369:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 0)) (.v 19))
private noncomputable def fr2370:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 17))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 19)))
private noncomputable def fr2371:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr2372:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr2373:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 1)) (.v 10))
private noncomputable def fr2374:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr2375:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr2376:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 7))) (.mul 28 (.v 16))) (.mul 6 (.v 8))) (.mul 12 (.v 4))) (.mul 6 (.v 17))) (.mul 87 (.v 1))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 5))) (.mul 2 (.v 11))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2377:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 11)) (.v 6))
private noncomputable def fr2378:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 12)) (.v 21))
private noncomputable def fr2379:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 22))
private noncomputable def fr2380:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 12)) (.v 21))
private noncomputable def fr2381:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 3)) (.v 22))
private noncomputable def fr2382:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 21))
private noncomputable def fr2383:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 2))
private noncomputable def fr2384:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 3)) (.v 21))
private noncomputable def fr2385:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 7)) (.mul 5 (.v 16))) (.v 8)) (.v 4)) (.mul 2 (.v 9))) (.v 17)) (.mul 16 (.v 1))) (.mul 4 (.v 18))) (.v 5)) (.v 11)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr2386:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 21))
private noncomputable def fr2387:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 15)) (.v 22))
private noncomputable def fr2388:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 23))
private noncomputable def fr2389:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 22)))
private noncomputable def fr2390:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr2391:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 12))
private noncomputable def fr2392:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr2393:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 21)) (.v 17))
private noncomputable def fr2394:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 21))
private noncomputable def fr2395:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 21)))
private noncomputable def fr2396:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 21))) (.mul 4 (.v 17)))
private noncomputable def fr2397:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 21)) (.mul 24 (.v 20)))
private noncomputable def fr2398:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr2399:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2400:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 20)) (.k 4))
private noncomputable def fr2401:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2402:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 20)) (.k 4))
private noncomputable def fr2403:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr2404:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 12))
private noncomputable def fr2405:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 9)) (.v 16))
private noncomputable def fr2406:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 11) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr2407:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 11)) (.mul 5 (.v 1))) (.mul 28 (.v 19))) (.mul 6 (.v 2))) (.mul 12 (.v 13))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 21 (.v 17))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr2408:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 0)) (.v 18)) (.v 5)) (.v 6))
private noncomputable def fr2409:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 9))) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr2410:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 13))
private noncomputable def fr2411:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 3))) (.mul 2 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.v 13)) (.mul 8 (.v 14)))
private noncomputable def fr2412:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 12))) (.mul 2 (.v 17)))
private noncomputable def fr2413:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 1))) (.mul 28 (.v 18))) (.mul 6 (.v 2))) (.mul 12 (.v 15))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr2414:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 7)) (.v 14))
private noncomputable def fr2415:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 11)) (.mul 4 (.v 13))) (.v 8))
private noncomputable def fr2416:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 3))
private noncomputable def fr2417:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 16)) (.mul 15 (.v 1))) (.mul 93 (.v 18))) (.mul 22 (.v 2))) (.mul 27 (.v 15))) (.mul 13 (.v 3))) (.mul 22 (.v 10))) (.mul 299 (.v 9))) (.mul 48 (.v 19))) (.mul 48 (.v 20))) (.mul 5 (.v 21))) (.mul 8 (.v 4))) (.v 7)) (.mul 24 (.v 22)))
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr491,fr0],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr491],[1,1]⟩,⟨[fr0,fr491],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr470,fr325],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr470,fr325],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr470,fr325],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr470,fr325],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩]
private theorem frk1:FQ.allOk 1 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩,⟨[fr470,fr325],[1,1]⟩,⟨[fr325,fr470],[1,1]⟩]
private theorem frk2:FQ.allOk 1 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr1259,fr1260],[1,1]⟩,⟨[fr1260,fr1259],[1,1]⟩,⟨[fr0,fr501,fr66],[1,1,1]⟩,⟨[fr1260,fr1259],[1,1]⟩,⟨[fr340,fr974,fr1477],[1,1,1]⟩,⟨[fr340,fr974,fr1477],[1,1,1]⟩]
private theorem frk3:FQ.allOk 2 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩,⟨[fr355,fr498,fr341,fr499],[1,1,2,1]⟩,⟨[fr340,fr500,fr501,fr498],[1,1,1,1]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr712,fr1,fr713,fr714],[1,1,1,1]⟩,⟨[fr340,fr500,fr501,fr603,fr1169],[1,1,1,1,1]⟩,⟨[fr340,fr500,fr501,fr603,fr1169],[1,1,1,1,1]⟩,⟨[fr340,fr500,fr501,fr603,fr1169],[1,1,1,1,1]⟩]
private theorem frk5:FQ.allOk 4 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩,⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩,⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩,⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩,⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩,⟨[fr340,fr971,fr972,fr150,fr819,fr973,fr974],[4,1,4,2,1,4,2]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr602,fr603,fr604,fr605,fr341,fr606,fr607],[4,2,4,4,1,2,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr1213,fr280,fr1214,fr150,fr940,fr1215,fr1216,fr1217],[1,1,2,1,4,1,2,2]⟩,⟨[fr1213,fr280,fr1214,fr150,fr940,fr1215,fr1216,fr1217],[1,1,2,1,4,1,2,2]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr0,fr602,fr603,fr604,fr605,fr341,fr606,fr607],[4,2,4,4,1,2,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩,⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr942],[2,4,4,1,2,4,4,1]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr937,fr498,fr938,fr939,fr325,fr940,fr941,fr1492,fr1493],[2,4,4,1,2,4,4,4,1]⟩,⟨[fr0,fr2009,fr1702,fr2010,fr280,fr1056,fr2011,fr2012,fr2013],[4,1,1,2,1,1,4,2,2]⟩,⟨[fr0,fr2009,fr1702,fr2010,fr280,fr1056,fr2011,fr2012,fr2013],[4,1,1,2,1,1,4,2,2]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr937,fr1155,fr1156,fr1157,fr325,fr575,fr365,fr1158,fr1159],[2,1,1,8,2,8,4,8,2]⟩,⟨[fr937,fr1155,fr1156,fr1157,fr325,fr575,fr365,fr1158,fr1159],[2,1,1,8,2,8,4,8,2]⟩,⟨[fr355,fr356,fr1549,fr1550,fr341,fr1551,fr1552,fr1553,fr1554],[2,2,2,1,6,4,8,2,1]⟩,⟨[fr937,fr1155,fr1156,fr1157,fr325,fr575,fr365,fr1158,fr1159],[2,1,1,8,2,8,4,8,2]⟩,⟨[fr355,fr356,fr1549,fr1550,fr341,fr1551,fr1552,fr1553,fr1554],[2,2,2,1,6,4,8,2,1]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr1291,fr193,fr357,fr1292,fr62,fr1466,fr287,fr1467,fr1468,fr204,fr336,fr1469],[1,16,16,1,1,1,12,4,6,2,16,4]⟩,⟨[fr1291,fr193,fr1470,fr153,fr1471,fr1472,fr336,fr1473,fr1474,fr1475,fr1476],[1,16,3,1,2,4,15,2,16,4,1]⟩,⟨[fr1291,fr193,fr1470,fr2083,fr275,fr147,fr153,fr1471,fr2084,fr336,fr1474,fr2085],[1,16,3,1,4,1,1,1,4,16,16,4]⟩]
private theorem frk10:FQ.allOk 11 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr1291,fr193,fr357,fr1292,fr1293,fr62,fr1294,fr155,fr1295,fr1296,fr336,fr1297,fr1298],[1,48,32,5,2,5,1,28,12,18,44,8,12]⟩,⟨[fr355,fr356,fr357,fr1478,fr205,fr341,fr1479,fr1480,fr1481,fr1482,fr1483,fr1484],[1,1,2,1,2,3,1,1,2,4,1,1]⟩]
private theorem frk11:FQ.allOk 12 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr602,fr1299,fr1300,fr1301,fr155,fr1302,fr1303,fr341,fr337,fr1304,fr1305,fr1306,fr1307],[8,3,3,3,3,28,12,14,45,48,2,12,12,3]⟩,⟨[fr937,fr2086,fr275,fr1702,fr2087,fr155,fr2088,fr325,fr1919,fr2089,fr2090,fr2091,fr2092,fr2093],[1,1,16,1,1,12,4,15,2,6,4,16,4,1]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr602,fr2316,fr2317,fr2318,fr27,fr2319,fr2320,fr973,fr2321,fr2322,fr2323,fr2324,fr2325],[34,2,2,2,1,2,2,8,2,2,22,8,1,8]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr66,fr193,fr194,fr195,fr3,fr196,fr8,fr197,fr198,fr199,fr200,fr201,fr202,fr86,fr203],[4,2,2,2,2,4,2,1,4,2,4,4,8,4,1]⟩,⟨[fr66,fr193,fr194,fr195,fr3,fr196,fr8,fr197,fr198,fr199,fr200,fr201,fr202,fr86,fr203],[4,2,2,2,2,4,2,1,4,2,4,4,8,4,1]⟩,⟨[fr0,fr1190,fr1191,fr275,fr1192,fr147,fr1193,fr1194,fr1195,fr1196,fr819,fr1138,fr1197,fr1198,fr1199,fr1200,fr767],[64,5,156,76,24,24,76,24,20,40,137,76,16,20,40,19,40]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr7,fr248,fr689,fr690,fr460,fr57,fr242,fr155,fr428,fr691,fr692],[12,24,50,234,100,300,3,25,18,300,50,24,10,18,378,36,50]⟩,⟨[fr2,fr205,fr4,fr7,fr1581,fr1582,fr200,fr1583,fr1584,fr365,fr48,fr357,fr242,fr155,fr1586,fr2365],[16,232,186,67,47,126,64,126,24,400,32,64,80,24,252,48]⟩,⟨[fr2,fr205,fr4,fr7,fr1581,fr1582,fr200,fr1583,fr1584,fr48,fr357,fr242,fr155,fr1586,fr2365,fr1015],[16,232,186,67,47,126,64,126,24,32,64,80,24,252,48,400]⟩,⟨[fr0,fr1062,fr155,fr62,fr1063,fr6,fr8,fr1886,fr2390,fr1592,fr2391,fr1594,fr1595,fr1178,fr1179,fr1597,fr1361,fr1118],[116,22,78,214,78,456,420,29,107,20,456,56,56,114,242,12,6,2]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr2,fr3,fr4,fr200,fr6,fr236,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr244,fr245,fr246],[4,36,21,84,84,6,21,6,4,84,4,21,41,4,8,2]⟩,⟨[fr2,fr205,fr3,fr4,fr7,fr200,fr50,fr247,fr248,fr54,fr249,fr250,fr242,fr155,fr58,fr243,fr251,fr252,fr100],[8,41,125,31,2,252,25,100,25,25,12,200,40,12,100,125,24,200,34]⟩,⟨[fr2,fr4,fr47,fr200,fr6,fr236,fr237,fr238,fr239,fr240,fr312,fr313,fr57,fr241,fr242,fr62,fr64,fr314],[11,160,1,654,210,320,160,320,10,654,28,1224,608,28,43,494,426,6]⟩,⟨[fr355,fr356,fr357,fr358,fr153,fr359,fr360,fr63,fr361,fr362,fr287,fr363,fr364,fr94,fr365,fr366,fr367,fr368],[50,54,112,5,42,2,112,18,8,27,32,8,12,16,73,56,8,27]⟩,⟨[fr2,fr3,fr48,fr200,fr50,fr637,fr54,fr638,fr639,fr640,fr58,fr212,fr641,fr147,fr18,fr642,fr643,fr644,fr100,fr269],[60,228,1008,700,184,412,184,48,1224,192,796,384,674,72,145,700,96,75,242,12]⟩,⟨[fr24,fr25,fr101,fr715,fr200,fr212,fr798,fr143,fr133,fr323,fr39,fr117,fr54,fr793,fr794,fr799,fr800,fr801],[303,606,18,606,1456,3150,150,1839,674,332,1448,1205,42,421,391,491,362,25]⟩,⟨[fr24,fr25,fr699,fr155,fr27,fr48,fr179,fr802,fr803,fr183,fr804,fr39,fr805,fr32,fr806,fr807,fr808,fr809,fr105],[150,300,300,826,128,1260,128,60,750,256,12,428,468,60,157,168,202,10,33]⟩,⟨[fr2,fr205,fr3,fr4,fr200,fr7,fr6,fr236,fr237,fr238,fr239,fr240,fr57,fr212,fr147,fr18,fr95,fr921,fr245,fr922],[4,62,32,46,160,7,126,18,25,18,6,160,20,24,30,80,12,48,24,48]⟩,⟨[fr2,fr205,fr3,fr4,fr200,fr7,fr6,fr236,fr237,fr238,fr239,fr240,fr57,fr212,fr147,fr18,fr95,fr943,fr944,fr259],[4,62,32,46,160,7,126,18,25,18,6,160,20,24,30,80,12,48,24,24]⟩,⟨[fr2,fr4,fr47,fr200,fr6,fr236,fr237,fr238,fr239,fr240,fr312,fr313,fr57,fr241,fr59,fr62,fr64,fr314],[11,203,1,826,210,406,203,406,10,826,28,1568,780,28,43,666,598,6]⟩,⟨[fr2,fr205,fr3,fr4,fr200,fr6,fr236,fr237,fr238,fr239,fr240,fr312,fr241,fr242,fr243,fr244],[1,2,9,5,21,21,1,5,1,1,21,2,2,5,10,1]⟩,⟨[fr2,fr47,fr7,fr200,fr980,fr981,fr982,fr983,fr57,fr984,fr242,fr198,fr985,fr62,fr943,fr986,fr987,fr988],[5,3,2,126,6,6,128,12,4,12,25,78,96,10,26,32,102,6]⟩,⟨[fr0,fr326,fr1130,fr328,fr205,fr155,fr1131,fr1132,fr1133,fr1134,fr272,fr1135,fr1136,fr1137,fr1138,fr486,fr1139,fr1140],[16,3,8,5,42,58,2,58,8,8,5,7,54,8,2,18,4,4]⟩,⟨[fr0,fr1062,fr1170,fr62,fr1183,fr29,fr212,fr1107,fr1184,fr1185,fr1178,fr1179,fr1074,fr1186,fr1187,fr1188,fr1189,fr1118],[2092,21,564,564,147,2646,632,126,2226,564,1950,2031,1436,523,15,827,252,1016]⟩,⟨[fr0,fr1062,fr62,fr200,fr1376,fr8,fr1590,fr1591,fr1592,fr1593,fr1594,fr1595,fr1178,fr1395,fr147,fr1596,fr1597,fr1361,fr1118],[160,30,74,634,1,588,40,37,28,634,76,76,46,448,114,448,18,4,4]⟩,⟨[fr0,fr1062,fr155,fr62,fr1160,fr1376,fr8,fr1590,fr2283,fr1591,fr2284,fr2285,fr1178,fr1179,fr2184,fr2286,fr2287,fr1361,fr1118],[248,4,134,256,150,28,504,62,75,53,24,424,264,428,512,44,48,34,36]⟩]
private theorem frk16:FQ.allOk 19 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr2,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr60,fr61,fr62,fr63,fr64,fr65],[4,36,476,266,238,476,476,119,238,24,476,80,952,92,952,1400,148,917,52,48]⟩,⟨[fr2,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr60,fr61,fr62,fr63,fr64,fr65],[4,36,476,266,238,476,476,119,238,24,476,80,952,92,952,1400,148,917,52,48]⟩,⟨[fr2,fr205,fr3,fr4,fr200,fr50,fr247,fr248,fr54,fr249,fr250,fr266,fr242,fr58,fr243,fr187,fr252,fr267,fr268,fr100,fr269],[11,109,121,18,210,29,114,18,29,10,228,28,50,170,128,56,228,14,6,60,1]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr329,fr330,fr331,fr332,fr333,fr334,fr6,fr335,fr79,fr48,fr202,fr336,fr337,fr338,fr339],[12,35,42,112,5,15,2,112,18,8,42,32,8,16,30,18,64,56,8,42]⟩,⟨[fr2,fr169,fr205,fr3,fr5,fr47,fr6,fr7,fr8,fr237,fr458,fr459,fr460,fr42,fr357,fr18,fr461,fr462,fr463,fr314],[2,65,12,16,24,4,78,3,84,8,4,78,12,4,16,66,4,2,12,6]⟩,⟨[fr325,fr326,fr327,fr471,fr205,fr472,fr473,fr474,fr475,fr312,fr476,fr275,fr241,fr6,fr63,fr336,fr477,fr86,fr478],[12,35,42,8,112,5,15,2,112,8,42,16,8,30,18,64,56,18,42]⟩,⟨[fr2,fr205,fr3,fr479,fr47,fr200,fr480,fr8,fr570,fr458,fr240,fr546,fr571,fr42,fr357,fr64,fr461,fr462,fr572,fr314],[8,46,64,98,16,316,12,336,32,16,316,264,49,16,64,4,16,8,49,24]⟩,⟨[fr2,fr4,fr5,fr47,fr6,fr8,fr653,fr13,fr333,fr654,fr242,fr79,fr29,fr147,fr169,fr64,fr655,fr656,fr100],[5,62,84,1,192,84,4,192,16,42,19,32,32,6,106,90,8,42,4]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr29,fr214,fr671,fr672,fr182,fr673,fr133,fr674,fr39,fr187,fr675,fr676,fr677,fr678,fr679,fr123],[2373,4746,493,13261,4974,28266,4974,1346,24201,4746,806,2413,806,4974,4746,16663,759,3753,1905,32,1840]⟩,⟨[fr2,fr680,fr205,fr3,fr681,fr682,fr187,fr528,fr683,fr684,fr29,fr685,fr57,fr155,fr17,fr686,fr687,fr688],[14,20,28,60,228,80,310,1,16,310,65,80,8,6,336,22,20,80]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr205,fr952,fr953,fr954,fr955,fr6,fr17,fr48,fr956,fr238,fr336,fr337,fr957,fr958,fr959],[8,27,22,60,3,14,7,2,60,22,8,8,14,8,2,26,24,4,22,4]⟩,⟨[fr2,fr680,fr102,fr3,fr989,fr47,fr140,fr990,fr991,fr992,fr242,fr198,fr993,fr62,fr147,fr994,fr995,fr996,fr100],[5,16,20,4,40,1,84,4,102,20,15,102,30,22,6,8,102,16,4]⟩,⟨[fr24,fr25,fr205,fr147,fr503,fr200,fr1002,fr1003,fr1004,fr110,fr133,fr1005,fr1006,fr212,fr1007,fr11,fr794,fr1008,fr1009,fr1010],[9,18,12,11,4,63,3,54,18,11,14,1,11,18,51,3,10,8,6,2]⟩,⟨[fr2,fr205,fr4,fr603,fr7,fr200,fr50,fr51,fr1011,fr248,fr54,fr1012,fr1013,fr48,fr242,fr58,fr1014,fr1015,fr1016],[4,48,56,8,2,68,2,4,4,1,2,4,8,49,16,8,4,84,8]⟩,⟨[fr66,fr67,fr1017,fr287,fr1018,fr1019,fr187,fr1020,fr1021,fr1022,fr1023,fr1024,fr48,fr1025,fr1026,fr1027,fr1028,fr1029],[120,152,120,320,102,143,648,327,534,594,144,184,768,1188,1496,96,24,296]⟩,⟨[fr66,fr67,fr1017,fr287,fr1018,fr1019,fr187,fr1020,fr1021,fr1022,fr1023,fr819,fr1024,fr48,fr1025,fr1027,fr1028,fr1029],[120,152,120,320,102,143,648,327,534,594,144,1496,184,768,1188,96,24,296]⟩,⟨[fr2,fr169,fr205,fr3,fr5,fr47,fr6,fr7,fr8,fr237,fr458,fr459,fr312,fr654,fr357,fr241,fr18,fr1579,fr314],[18,425,122,114,160,22,568,16,588,57,28,568,40,80,80,40,448,80,36]⟩,⟨[fr2,fr205,fr4,fr603,fr7,fr1581,fr1582,fr1583,fr1584,fr365,fr1585,fr48,fr242,fr1586,fr429,fr1587,fr1588,fr1589,fr100],[196,1888,1258,512,357,399,798,798,152,3492,512,586,628,1084,236,240,512,4,220]⟩,⟨[fr0,fr1062,fr1632,fr102,fr1646,fr1647,fr140,fr1635,fr1648,fr39,fr1649,fr1639,fr1641,fr147,fr1650,fr1651,fr1643,fr1644,fr1652,fr1118],[32,92,232,153,300,6,1848,88,1980,79,153,376,1484,663,1980,8,116,232,60,16]⟩,⟨[fr325,fr326,fr1130,fr153,fr2000,fr155,fr2001,fr2002,fr2003,fr1324,fr2004,fr2005,fr2006,fr357,fr2007,fr2008,fr404,fr61,fr136],[12,46,8,112,7,26,2,4,4,27,2,112,8,16,8,8,56,18,42]⟩,⟨[fr2,fr3,fr4,fr200,fr7,fr6,fr2109,fr2110,fr8,fr2111,fr237,fr424,fr240,fr2112,fr140,fr2113,fr147,fr64,fr280,fr2114,fr100],[8,28,74,280,7,62,8,16,48,16,61,6,280,24,48,32,6,128,94,12,8]⟩,⟨[fr2,fr3,fr4,fr200,fr7,fr6,fr2109,fr2110,fr8,fr2111,fr237,fr424,fr240,fr2112,fr140,fr2113,fr147,fr64,fr280,fr2114,fr100],[8,28,74,280,7,62,8,16,48,16,61,6,280,24,48,32,6,128,94,12,8]⟩,⟨[fr2,fr3,fr4,fr200,fr7,fr6,fr2109,fr2110,fr8,fr2111,fr237,fr424,fr240,fr2112,fr140,fr2113,fr147,fr64,fr280,fr2114,fr100],[8,28,74,280,7,62,8,16,48,16,61,6,280,24,48,32,6,128,94,12,8]⟩,⟨[fr325,fr326,fr1130,fr153,fr2000,fr155,fr2001,fr2002,fr2003,fr1324,fr2004,fr2005,fr2006,fr357,fr2007,fr2008,fr404,fr61,fr136],[12,46,8,112,7,26,2,4,4,27,2,112,8,16,8,8,56,18,42]⟩,⟨[fr0,fr1089,fr25,fr1090,fr263,fr29,fr2366,fr187,fr1423,fr2367,fr2368,fr1977,fr287,fr2369,fr1097,fr587,fr575,fr1101,fr150,fr2370,fr2371],[20,10,20,1,9,650,2,126,170,6,650,20,40,10,23,176,544,124,340,5,12]⟩,⟨[fr2,fr3,fr4,fr200,fr7,fr6,fr2109,fr2110,fr8,fr2111,fr237,fr424,fr240,fr2112,fr140,fr2113,fr147,fr64,fr280,fr2114,fr100],[8,28,74,280,7,62,8,16,48,16,61,6,280,24,48,32,6,128,94,12,8]⟩,⟨[fr2,fr680,fr205,fr3,fr681,fr682,fr187,fr528,fr683,fr684,fr29,fr685,fr57,fr155,fr17,fr686,fr687,fr688],[14,20,28,60,228,80,310,1,16,310,65,80,8,6,336,22,20,80]⟩,⟨[fr2,fr169,fr205,fr3,fr5,fr47,fr6,fr7,fr8,fr237,fr458,fr459,fr312,fr654,fr357,fr241,fr18,fr1579,fr314],[18,425,122,114,160,22,568,16,588,57,28,568,40,80,80,40,448,80,36]⟩]
private theorem frk17:FQ.allOk 20 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22,fr23],[46,188,472,216,990,3,924,90,31,90,44,990,4,216,60,16,260,8,112,28,216,30]⟩,⟨[fr0,fr149,fr150,fr151,fr152,fr153,fr154,fr155,fr156,fr157,fr136,fr158,fr159,fr160,fr161,fr162,fr163,fr164,fr165,fr166,fr167,fr168],[18,12,12,38,6,56,5,42,10,11,10,2,56,3,16,4,16,14,8,8,2,3]⟩,⟨[fr2,fr169,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr170,fr57,fr171,fr163,fr59,fr18,fr172,fr173,fr174,fr175,fr23],[156,2981,1392,3404,14,3192,310,155,310,152,3404,696,16,196,64,648,3178,32,392,98,696,108]⟩,⟨[fr2,fr176,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr17,fr59,fr18,fr19,fr20,fr21,fr22,fr23],[46,862,404,990,3,924,90,45,90,44,990,4,202,60,16,188,58,8,112,28,202,30]⟩,⟨[fr2,fr169,fr5,fr47,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr170,fr110,fr208,fr59,fr18,fr209,fr210,fr175,fr23],[32,635,296,8,712,4,672,62,31,62,32,712,148,8,36,136,670,80,22,148,24]⟩,⟨[fr24,fr25,fr101,fr103,fr29,fr212,fr213,fr214,fr215,fr216,fr217,fr218,fr219,fr220,fr39,fr140,fr221,fr54,fr118,fr222,fr223,fr123],[3,6,3,15,63,14,17,32,17,3,78,6,12,12,32,6,46,9,11,32,13,3]⟩,⟨[fr24,fr25,fr101,fr263,fr29,fr212,fr213,fr214,fr215,fr216,fr217,fr218,fr219,fr133,fr39,fr135,fr140,fr221,fr54,fr264,fr265,fr123],[54,108,10,31,504,438,42,42,42,24,522,108,44,44,130,108,196,522,52,22,26,9]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr204,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22],[32,136,329,132,720,6,588,90,47,90,28,720,60,8,132,60,32,205,16,104,26,132]⟩,⟨[fr340,fr341,fr342,fr343,fr275,fr344,fr205,fr345,fr346,fr103,fr347,fr348,fr86,fr349,fr350,fr162,fr163,fr351,fr352,fr166,fr353,fr354],[12,12,38,6,56,5,42,10,11,10,2,56,18,3,16,4,16,14,8,8,2,3]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr18,fr20,fr21,fr22,fr23,fr100,fr269],[176,688,1697,792,3648,3360,330,113,330,160,3648,56,792,252,961,392,98,792,96,48,16]⟩,⟨[fr2,fr204,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr20,fr21,fr22,fr269],[32,60,136,395,132,720,6,588,90,113,90,28,720,8,66,60,139,104,26,66,16]⟩,⟨[fr2,fr176,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr20,fr21,fr22,fr23,fr269],[46,580,188,216,990,3,924,90,139,90,44,990,4,108,60,152,112,28,108,30,8]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr315,fr212,fr464,fr316,fr317,fr465,fr218,fr128,fr323,fr221,fr54,fr118,fr466,fr467,fr468,fr469,fr123],[726,1452,1046,9510,3040,794,22134,1452,794,1054,25188,1452,5092,1710,14022,2058,241,3640,2546,5571,24,958]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr29,fr214,fr573,fr216,fr217,fr574,fr218,fr128,fr323,fr221,fr54,fr575,fr466,fr467,fr576,fr469,fr123],[1028,2056,1428,12972,4282,30198,2056,1113,1438,35100,1113,2056,7088,2258,19576,2934,482,5032,3544,7747,30,1318]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr17,fr187,fr147,fr64,fr670,fr22,fr100,fr269],[80,606,304,992,418,1844,1344,8,156,8,64,1844,256,209,512,512,96,212,128,209,48,16]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr263,fr29,fr946,fr671,fr947,fr948,fr182,fr128,fr133,fr323,fr39,fr949,fr187,fr675,fr54,fr919,fr678],[85,214,12,182,85,60,689,22,37,752,44,170,129,100,73,44,129,214,623,53,236,52]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr18,fr22,fr23,fr100,fr269],[22,49,86,206,99,456,420,29,8,29,20,456,56,99,56,114,99,12,6,2]⟩,⟨[fr2,fr204,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr269],[16,30,52,68,191,66,360,3,294,32,50,32,14,360,56,33,56,63,33,8]⟩,⟨[fr2,fr169,fr205,fr3,fr5,fr47,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr23],[8,105,22,34,40,2,178,1,168,10,22,10,8,178,20,20,20,128,20,6]⟩,⟨[fr2,fr176,fr205,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr23,fr269],[46,566,112,188,216,990,3,924,62,125,62,44,990,116,108,116,138,108,30,8]⟩,⟨[fr24,fr25,fr699,fr1079,fr1080,fr8,fr1081,fr1082,fr1083,fr1050,fr906,fr1084,fr1085,fr27,fr42,fr378,fr974,fr1086,fr1087,fr1088],[30,186,186,71,38,1044,63,305,12,1044,28,126,26,306,12,894,610,78,184,2]⟩,⟨[fr0,fr1062,fr1170,fr62,fr1171,fr1065,fr29,fr1172,fr187,fr1173,fr1174,fr1175,fr1176,fr1177,fr1178,fr1179,fr1074,fr1180,fr1181,fr1182,fr1118],[1900,30,174,1764,348,16,3180,210,3780,174,621,180,3180,174,2154,3228,506,475,348,360,254]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr1183,fr29,fr1106,fr32,fr1107,fr1246,fr1247,fr1074,fr1248,fr941,fr1113,fr1186,fr1249,fr1250,fr1189,fr1118],[292,1,23,99,396,7,126,76,76,6,396,99,318,578,290,96,73,289,99,12,298]⟩,⟨[fr0,fr1089,fr25,fr1261,fr147,fr1262,fr200,fr1263,fr1264,fr128,fr1265,fr1266,fr1267,fr32,fr477,fr1268,fr1269,fr1270,fr1271,fr1272,fr1273],[52,20,40,40,76,23,504,24,384,76,76,338,176,24,18,23,8,40,24,2,102]⟩,⟨[fr24,fr25,fr699,fr147,fr1010,fr1282,fr6,fr8,fr1283,fr1284,fr1285,fr1286,fr1005,fr1287,fr1288,fr513,fr1057,fr1087,fr1289,fr1290],[110,220,220,128,4,35,1512,1340,2,62,72,900,40,804,152,72,55,304,228,12]⟩,⟨[fr1362,fr1363,fr275,fr153,fr1364,fr1365,fr1366,fr1367,fr1368,fr340,fr1369,fr1370,fr1371,fr1372,fr819,fr1373,fr486,fr1374,fr1375],[8,5,42,66,2,2,58,2,6,16,6,12,2,50,17,2,18,10,2]⟩,⟨[fr66,fr67,fr1017,fr287,fr1018,fr187,fr1019,fr140,fr1020,fr1021,fr1555,fr1556,fr1434,fr1024,fr48,fr1557,fr1026,fr1558,fr1029],[24,152,24,224,150,96,143,840,279,534,546,144,96,184,768,1092,1400,24,296]⟩,⟨[fr2,fr176,fr205,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr23,fr269],[46,566,112,188,216,990,3,924,62,125,62,44,990,116,108,116,138,108,30,8]⟩,⟨[fr2,fr205,fr4,fr603,fr7,fr200,fr980,fr8,fr1598,fr1599,fr1600,fr1601,fr1602,fr242,fr429,fr1015,fr1603,fr1604,fr433,fr100],[14,17,15,36,8,180,9,141,18,18,12,141,36,52,159,137,18,36,6,8]⟩,⟨[fr0,fr1190,fr1608,fr1609,fr155,fr287,fr1610,fr1611,fr198,fr1612,fr1613,fr1614,fr1615,fr1616,fr1617,fr3,fr11,fr1618,fr1619,fr1620,fr1191],[48,3,8,10,84,176,4,112,29,16,3,24,16,124,24,25,36,12,8,16,8]⟩,⟨[fr0,fr974,fr1715,fr1716,fr502,fr503,fr200,fr1717,fr29,fr212,fr1718,fr1719,fr1720,fr287,fr1721,fr1722,fr204,fr1723,fr1724,fr1725,fr1726],[664,36,16,117,708,16,16,10,84,808,4,112,117,32,24,274,591,166,8,16,174]⟩,⟨[fr2,fr204,fr680,fr102,fr1733,fr603,fr1734,fr106,fr40,fr1735,fr991,fr1736,fr57,fr242,fr119,fr18,fr1737,fr1738,fr1739,fr269],[92,294,376,634,634,376,51,1974,2248,94,2448,634,108,472,2689,1748,188,376,50,100]⟩,⟨[fr2,fr205,fr4,fr603,fr7,fr200,fr980,fr8,fr1598,fr1599,fr1600,fr1601,fr1602,fr242,fr429,fr1015,fr1603,fr1604,fr433,fr100],[14,17,15,36,8,180,9,141,18,18,12,141,36,52,159,137,18,36,6,8]⟩,⟨[fr2,fr169,fr1706,fr780,fr1815,fr47,fr7,fr106,fr40,fr1816,fr1817,fr176,fr153,fr1818,fr57,fr59,fr147,fr1819,fr1820],[18,47,104,186,186,50,29,546,692,26,692,784,104,186,32,242,126,52,104]⟩,⟨[fr2,fr169,fr1706,fr780,fr1815,fr47,fr603,fr7,fr106,fr40,fr1816,fr1817,fr1818,fr57,fr242,fr243,fr1819,fr1820,fr1821],[18,1461,20,312,312,92,20,71,1428,1238,68,1238,312,200,1352,1088,10,20,126]⟩,⟨[fr0,fr974,fr1825,fr1826,fr153,fr1827,fr287,fr1828,fr1829,fr1830,fr1831,fr1832,fr1833,fr1834,fr1835,fr1836,fr1837,fr1838,fr1839,fr1840,fr1841],[1896,666,184,880,242,185,1554,5,348,74,2072,296,184,296,444,2028,938,336,178,104,296]⟩]
private theorem frk18:FQ.allOk 21 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr0,fr974,fr1825,fr357,fr1826,fr153,fr1827,fr287,fr1828,fr1842,fr1843,fr1844,fr1833,fr1845,fr1846,fr1847,fr1848,fr1849,fr1850,fr1851,fr1852],[528,108,13,5,13,20,30,252,122,12,336,48,13,48,72,300,264,20,16,168,216]⟩,⟨[fr0,fr1062,fr202,fr1170,fr1171,fr29,fr1853,fr1122,fr1854,fr1529,fr1855,fr1531,fr1178,fr1856,fr1857,fr1858,fr1533,fr1859,fr1860,fr1861,fr1118],[224,25,30,42,154,420,56,20,510,80,42,80,95,342,84,56,112,16,8,43,48]⟩,⟨[fr1362,fr1363,fr275,fr153,fr1364,fr1365,fr1366,fr1367,fr1368,fr340,fr1369,fr1370,fr1371,fr1372,fr819,fr1373,fr486,fr1374,fr1375],[8,5,42,66,2,2,58,2,6,16,6,12,2,50,17,2,18,10,2]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr1183,fr29,fr1106,fr32,fr1107,fr1246,fr1247,fr1074,fr332,fr941,fr1113,fr1408,fr1249,fr1250,fr1189,fr1118],[286,1,23,99,396,7,126,76,76,6,396,99,172,219,290,96,286,143,99,12,152]⟩,⟨[fr2,fr3,fr479,fr47,fr49,fr6,fr8,fr2036,fr533,fr2037,fr2038,fr357,fr2039,fr641,fr147,fr63,fr1912,fr1151,fr2040,fr2041],[3,87,7,49,31,336,412,16,412,52,7,104,52,358,102,107,80,54,7,6]⟩,⟨[fr2,fr3,fr4,fr5,fr47,fr6,fr7,fr8,fr9,fr11,fr2094,fr2095,fr48,fr2096,fr57,fr155,fr79,fr2097,fr2098,fr2099,fr269],[5,23,105,33,5,140,5,4,10,10,12,140,24,33,24,18,252,1,33,2,18]⟩,⟨[fr2,fr205,fr3,fr479,fr200,fr6,fr8,fr2177,fr2178,fr2179,fr2180,fr128,fr2181,fr187,fr2182,fr64,fr2183,fr2184,fr2185,fr2186,fr2187,fr269],[70,147,250,66,1428,473,418,33,68,1493,176,151,151,352,860,101,33,478,88,76,4,118]⟩,⟨[fr2,fr4,fr5,fr6,fr2109,fr29,fr8,fr2273,fr2274,fr2275,fr177,fr59,fr212,fr2182,fr64,fr1397,fr2276,fr2277,fr2278,fr100,fr269],[140,322,182,2856,42,2830,536,136,2830,352,91,500,704,1898,46,924,176,91,8,20,84]⟩,⟨[fr0,fr1062,fr1063,fr1064,fr8,fr29,fr1886,fr2311,fr1890,fr2312,fr2313,fr1178,fr212,fr1074,fr27,fr941,fr1408,fr2314,fr1249,fr2315,fr1118],[814,5,62,84,192,84,106,4,192,16,42,19,32,208,6,90,422,8,211,42,212]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr29,fr1414,fr2326,fr2327,fr32,fr2328,fr2095,fr654,fr2329,fr2330,fr2208,fr2098,fr2331],[8,150,104,492,198,584,44,1008,152,4,15,39,4,48,584,84,42,4,128,84,8]⟩,⟨[fr24,fr25,fr101,fr103,fr1154,fr1251,fr187,fr140,fr2351,fr2212,fr2213,fr508,fr287,fr106,fr697,fr2347,fr575,fr2129,fr2215,fr2216,fr2131],[120,240,18,234,234,39,2268,1116,117,108,1396,240,320,240,1118,232,82,300,20,288,18]⟩,⟨[fr0,fr1333,fr1334,fr48,fr2352,fr2353,fr29,fr2354,fr212,fr2355,fr2356,fr2357,fr2358,fr2359,fr200,fr106,fr2360,fr2361,fr2362,fr2363,fr2364],[144,96,152,272,114,149,648,333,48,546,594,144,96,184,768,96,1188,1496,12,24,296]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr18,fr22,fr23,fr100,fr269],[22,49,86,206,99,456,420,29,8,29,20,456,56,99,56,114,99,12,6,2]⟩,⟨[fr2,fr204,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr269],[16,30,52,68,191,66,360,3,294,32,50,32,14,360,56,33,56,63,33,8]⟩,⟨[fr2,fr176,fr205,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr177,fr16,fr18,fr22,fr23,fr269],[46,566,112,188,216,990,3,924,62,125,62,44,990,116,108,116,138,108,30,8]⟩,⟨[fr24,fr25,fr101,fr200,fr263,fr149,fr29,fr1559,fr213,fr2398,fr215,fr2399,fr204,fr508,fr212,fr287,fr323,fr106,fr1099,fr697,fr2400,fr1000],[42,220,3,221,27,25,106,34,25,68,25,18,318,220,34,120,69,220,136,220,220,36]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr263,fr29,fr212,fr1931,fr1934,fr2401,fr2368,fr1977,fr2159,fr2369,fr1669,fr140,fr697,fr136,fr2402,fr2371],[44,2,4,8,22,2,178,168,11,11,8,178,4,20,20,12,4,128,30,128,6]⟩]
private theorem frk19:FQ.allOk 21 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr91,fr92,fr93,fr94,fr18,fr95,fr96,fr97,fr98,fr99,fr100],[352,1376,3395,1592,7296,6720,670,32,211,670,320,7296,104,1592,500,32,1923,32,792,198,1592,192,112]⟩,⟨[fr24,fr25,fr101,fr102,fr103,fr104,fr140,fr106,fr107,fr141,fr110,fr142,fr143,fr144,fr114,fr39,fr82,fr117,fr54,fr118,fr145,fr146,fr123],[34,68,2,31,54,62,294,112,45,68,45,14,248,68,31,68,68,124,2,40,36,28,22]⟩,⟨[fr24,fr25,fr62,fr155,fr178,fr179,fr103,fr180,fr181,fr182,fr128,fr183,fr184,fr39,fr185,fr186,fr187,fr188,fr32,fr189,fr190,fr191,fr192],[600,1200,444,5040,827,1042,827,240,3000,1200,229,759,2,2558,116,229,1196,2731,240,66,760,1,40]⟩,⟨[fr2,fr204,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr177,fr206,fr94,fr18,fr95,fr96,fr207,fr22],[24,54,4,108,318,106,568,7,462,78,16,85,78,22,568,53,44,16,110,16,88,22,53]⟩,⟨[fr2,fr176,fr5,fr6,fr7,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr177,fr211,fr206,fr94,fr59,fr18,fr95,fr96,fr207,fr22,fr99],[78,1493,700,1702,7,1596,160,16,72,160,76,1702,350,4,96,16,324,97,16,196,50,350,54]⟩,⟨[fr24,fr25,fr205,fr224,fr225,fr27,fr226,fr227,fr182,fr128,fr211,fr228,fr229,fr230,fr187,fr231,fr147,fr32,fr232,fr233,fr234,fr235],[5,10,21,9,4,9,1,28,10,8,5,6,6,5,6,35,15,9,12,4,4,4]⟩,⟨[fr24,fr25,fr62,fr155,fr178,fr179,fr103,fr180,fr181,fr182,fr128,fr183,fr184,fr39,fr186,fr187,fr188,fr32,fr232,fr191,fr253,fr105],[12,24,16,84,13,22,13,4,72,24,7,13,2,18,7,20,69,4,4,1,8,8]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr204,fr91,fr92,fr93,fr94,fr18,fr95,fr96,fr97,fr369,fr98],[40,152,341,144,816,672,106,8,53,106,32,816,48,40,144,84,8,241,36,88,22,28,144]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr204,fr91,fr383,fr57,fr93,fr94,fr18,fr95,fr369,fr98],[20,76,135,28,408,336,86,4,79,86,16,408,24,64,14,88,64,4,145,106,102,14]⟩,⟨[fr355,fr356,fr357,fr358,fr153,fr384,fr385,fr386,fr387,fr61,fr388,fr389,fr155,fr390,fr391,fr392,fr8,fr365,fr393,fr394,fr395,fr396],[46,62,120,5,26,8,4,2,120,18,8,31,40,8,12,8,8,93,64,8,31,8]⟩,⟨[fr24,fr25,fr62,fr397,fr48,fr398,fr399,fr54,fr400,fr401,fr61,fr218,fr219,fr211,fr220,fr39,fr402,fr140,fr403,fr404,fr405,fr406,fr407],[138,276,174,95,756,180,302,180,36,812,156,276,60,52,116,190,52,164,760,14,28,42,7]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr236,fr423,fr238,fr424,fr425,fr426,fr92,fr427,fr428,fr429,fr147,fr18,fr430,fr431,fr432,fr433,fr269],[9,35,38,19,168,44,60,44,8,186,24,19,24,60,38,2,54,148,33,19,4,34]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr236,fr423,fr237,fr238,fr424,fr425,fr426,fr383,fr427,fr428,fr429,fr147,fr18,fr430,fr431,fr432,fr269],[10,38,41,14,168,52,64,13,52,8,204,32,7,32,64,44,12,55,160,38,7,40]⟩,⟨[fr2,fr3,fr479,fr47,fr200,fr480,fr51,fr52,fr55,fr492,fr493,fr494,fr357,fr58,fr140,fr61,fr486,fr64,fr495,fr496,fr497,fr65],[17,91,489,13,1220,19,20,199,22,1220,40,489,40,40,358,334,1035,758,153,40,489,24]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr15,fr206,fr94,fr18,fr96,fr207,fr577,fr22,fr99],[100,56,440,1147,528,2292,18,2184,194,32,37,194,104,2292,528,124,32,579,248,62,32,528,84]⟩,⟨[fr0,fr149,fr150,fr151,fr152,fr153,fr154,fr155,fr156,fr592,fr136,fr593,fr594,fr595,fr596,fr597,fr598,fr58,fr599,fr378,fr600,fr601],[72,102,8,240,90,228,20,168,24,32,24,8,228,32,45,16,32,32,40,4,32,45]⟩,⟨[fr2,fr176,fr205,fr5,fr6,fr7,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr177,fr211,fr57,fr94,fr59,fr96,fr207,fr577,fr22,fr99],[134,4558,282,2038,4422,135,4620,338,184,77,338,220,4422,1019,292,252,184,892,292,146,184,1019,294]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr315,fr212,fr608,fr187,fr609,fr141,fr316,fr513,fr610,fr611,fr35,fr612,fr323,fr613,fr614,fr615,fr616,fr617],[16,32,100,32,976,607,2292,10,2184,210,32,577,210,104,2292,32,140,591,1127,248,70,32,84]⟩,⟨[fr24,fr25,fr62,fr155,fr287,fr618,fr619,fr136,fr620,fr621,fr182,fr622,fr211,fr623,fr39,fr624,fr187,fr625,fr32,fr626,fr627,fr628,fr629],[702,1404,862,4389,1329,849,1518,849,209,4011,1404,192,193,430,1042,193,928,3811,593,119,563,238,7]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr8,fr9,fr666,fr11,fr667,fr13,fr668,fr92,fr163,fr140,fr187,fr147,fr64,fr669,fr98,fr100,fr269],[50,353,190,574,287,1204,656,5,46,5,40,1204,160,287,320,320,92,60,184,80,287,30,10]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr693,fr30,fr464,fr316,fr32,fr694,fr695,fr218,fr211,fr133,fr39,fr696,fr140,fr17,fr697,fr54,fr698,fr123],[1016,2032,16,104,992,49,1222,1548,49,1222,432,5368,2032,568,1418,1352,568,2032,9072,4728,336,72,1320]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr200,fr305,fr140,fr141,fr790,fr143,fr791,fr133,fr323,fr40,fr117,fr793,fr794,fr795,fr614,fr800,fr617],[124,248,34,248,119,259,119,1596,476,76,1460,119,12,302,64,1200,82,444,476,64,16,120]⟩,⟨[fr24,fr25,fr720,fr721,fr900,fr48,fr444,fr6,fr901,fr902,fr903,fr904,fr905,fr906,fr106,fr907,fr908,fr909,fr910,fr911,fr912,fr913],[30,60,54,60,13,163,13,126,52,6,168,13,22,36,24,124,24,40,52,24,32,26]⟩,⟨[fr24,fr25,fr101,fr787,fr779,fr780,fr200,fr103,fr105,fr106,fr555,fr759,fr782,fr783,fr133,fr323,fr918,fr919,fr920,fr915,fr146],[56,112,4,366,112,125,235,22,125,504,156,24,424,125,38,70,36,112,134,18,48]⟩,⟨[fr2,fr3,fr4,fr5,fr47,fr6,fr7,fr236,fr481,fr482,fr238,fr483,fr459,fr92,fr357,fr428,fr950,fr951,fr169,fr64,fr432,fr490],[41,343,882,485,69,1940,314,142,504,504,142,96,1940,485,440,1008,1008,150,1030,294,485,42]⟩,⟨[fr340,fr341,fr342,fr343,fr275,fr344,fr370,fr960,fr961,fr962,fr963,fr964,fr212,fr965,fr377,fr8,fr336,fr393,fr966,fr61,fr967,fr968],[2,24,79,66,204,14,8,21,4,204,16,66,48,8,48,26,95,92,16,36,16,66]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr51,fr52,fr55,fr690,fr493,fr92,fr357,fr58,fr140,fr969,fr147,fr169,fr64,fr487,fr496,fr970],[16,56,141,137,368,10,24,63,12,368,48,137,48,48,78,40,12,163,64,45,48,137]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr305,fr140,fr997,fr112,fr791,fr133,fr323,fr39,fr117,fr136,fr54,fr998,fr999,fr1000,fr123],[140,280,4,280,87,87,1092,52,928,87,284,204,744,860,93,28,116,928,104,92]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr200,fr305,fr149,fr140,fr141,fr790,fr143,fr791,fr323,fr40,fr117,fr793,fr794,fr795,fr614,fr1001,fr617],[12,24,4,24,13,21,13,4,168,48,8,156,13,32,8,128,8,52,52,8,8,12]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr200,fr305,fr149,fr140,fr141,fr790,fr143,fr791,fr323,fr40,fr117,fr797,fr794,fr795,fr614,fr1001,fr617],[12,24,4,24,13,21,13,4,168,48,8,156,13,32,8,128,8,52,52,8,24,12]⟩,⟨[fr0,fr341,fr193,fr1141,fr153,fr205,fr1142,fr1143,fr1144,fr1145,fr1146,fr1147,fr1148,fr150,fr54,fr1149,fr1150,fr1151,fr1152,fr1153,fr1154],[64,24,9,10,84,176,4,112,16,9,16,100,32,10,36,47,16,28,16,9,16]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr8,fr1161,fr1108,fr1162,fr1163,fr1164,fr1165,fr1074,fr27,fr941,fr1113,fr1166,fr1151,fr1167,fr1168,fr98,fr1118],[408,15,57,153,252,532,12,646,48,153,48,106,144,18,340,104,102,588,48,153,153,156]⟩,⟨[fr0,fr326,fr327,fr275,fr328,fr205,fr923,fr103,fr1218,fr1219,fr1220,fr1221,fr1222,fr1223,fr514,fr337,fr86,fr332,fr1224,fr1225,fr1226,fr1227],[12,50,22,92,5,42,10,10,2,92,8,22,8,26,20,36,18,12,3,10,22,18]⟩,⟨[fr0,fr1062,fr62,fr1160,fr1376,fr8,fr29,fr1390,fr1391,fr1392,fr1393,fr1394,fr1395,fr27,fr486,fr941,fr1113,fr1396,fr1397,fr1398,fr1399,fr1118],[384,48,204,732,9,882,3298,42,2626,168,732,168,334,90,1299,1546,428,192,2460,168,732,24]⟩,⟨[fr2,fr408,fr3,fr527,fr1413,fr29,fr1414,fr1415,fr32,fr1416,fr1317,fr1417,fr1418,fr1419,fr663,fr18,fr1420,fr1323,fr1421,fr100,fr269],[1000,671,5440,9224,1090,41328,4455,4612,4455,1968,30412,2016,671,2016,10294,14275,20432,1621,244,4384,3652]⟩,⟨[fr2,fr408,fr3,fr527,fr8,fr9,fr1315,fr11,fr90,fr1317,fr1417,fr1491,fr1419,fr663,fr18,fr1537,fr1321,fr1538,fr1323,fr99,fr100,fr269],[1012,804,3956,7328,19320,2614,3262,2614,920,20976,2576,804,2576,5846,10131,46,14428,92,1257,552,6800,92]⟩]
private theorem frk20:FQ.allOk 22 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr24,fr25,fr101,fr715,fr103,fr1238,fr187,fr609,fr357,fr758,fr1240,fr513,fr759,fr1241,fr212,fr133,fr1541,fr17,fr117,fr54,fr1548,fr123],[372,1080,12,1080,380,584,2076,602,1416,168,491,602,168,2076,93,812,336,2856,1052,96,28,496]⟩,⟨[fr24,fr25,fr101,fr715,fr738,fr739,fr1605,fr263,fr82,fr298,fr357,fr741,fr742,fr486,fr48,fr1606,fr287,fr135,fr117,fr1607,fr310,fr746],[86,172,1,172,72,60,93,69,378,502,136,18,502,156,12,60,136,119,470,9,36,72]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr1501,fr103,fr1653,fr40,fr1654,fr112,fr211,fr1097,fr1655,fr117,fr54,fr1100,fr1102,fr1656,fr1509,fr1657,fr123],[18,35,70,9,70,92,31,22,483,23,626,123,98,123,619,153,188,22,46,92,67,132]⟩,⟨[fr2,fr680,fr102,fr3,fr47,fr1658,fr140,fr106,fr1659,fr6,fr1660,fr1661,fr1662,fr1663,fr1664,fr187,fr992,fr357,fr59,fr147,fr1665,fr1666],[18,40,186,82,50,45,418,692,32,64,32,26,692,64,566,59,186,64,56,126,52,104]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr1501,fr739,fr103,fr40,fr82,fr1654,fr112,fr1667,fr1668,fr1669,fr1670,fr1671,fr1656,fr1509,fr1657,fr1672,fr123],[530,71,142,20,142,38,252,214,924,411,44,847,252,361,665,704,168,19,38,218,69,265]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr1686,fr1687,fr140,fr106,fr357,fr1688,fr1689,fr1690,fr82,fr814,fr1691,fr734,fr735,fr1692],[16,32,36,32,16,29,17,13,64,2,84,144,32,4,112,29,32,11,36,8,16,16]⟩,⟨[fr0,fr1190,fr1693,fr275,fr153,fr1694,fr48,fr1695,fr1696,fr1697,fr1698,fr1699,fr212,fr1700,fr1460,fr1701,fr1702,fr513,fr1703,fr380,fr1704,fr1705],[638,64,170,598,1367,155,310,155,58,973,64,64,310,194,246,714,61,186,4,64,197,7]⟩,⟨[fr2,fr176,fr1706,fr780,fr3,fr7,fr140,fr106,fr1707,fr8,fr1660,fr1708,fr1709,fr1710,fr1711,fr357,fr242,fr147,fr64,fr1712,fr1713,fr1714],[63,1806,136,660,292,162,1468,2814,116,232,116,92,2456,232,660,232,197,450,6,184,368,179]⟩,⟨[fr0,fr1089,fr25,fr1090,fr787,fr1822,fr780,fr200,fr105,fr106,fr40,fr1514,fr782,fr783,fr1668,fr1669,fr54,fr1823,fr1824,fr123],[92,70,140,2,430,140,151,61,151,546,464,26,464,151,142,102,14,58,52,46]⟩,⟨[fr325,fr602,fr1608,fr1946,fr205,fr1947,fr1948,fr1949,fr1950,fr603,fr1951,fr1952,fr341,fr136,fr1919,fr1149,fr1953,fr1954,fr1955,fr1956],[24,9,104,10,84,4,112,16,9,32,16,100,10,36,48,47,28,16,88,9]⟩,⟨[fr0,fr1062,fr62,fr1160,fr1065,fr6,fr1957,fr29,fr1958,fr1391,fr1392,fr1959,fr1394,fr1395,fr27,fr332,fr941,fr1113,fr1397,fr1398,fr1399,fr1361],[96,15,57,153,3,252,24,838,12,646,48,153,48,106,18,282,340,104,588,48,153,12]⟩,⟨[fr0,fr1089,fr25,fr62,fr1079,fr288,fr1262,fr6,fr1973,fr8,fr1974,fr1975,fr1976,fr1977,fr29,fr1978,fr1979,fr1980,fr215,fr1981,fr1982,fr1983,fr1984],[316,62,124,128,65,128,59,1512,48,844,64,72,900,124,56,62,40,770,72,118,31,228,12]⟩,⟨[fr24,fr25,fr101,fr103,fr1154,fr212,fr187,fr357,fr2124,fr2125,fr2126,fr695,fr508,fr2127,fr106,fr697,fr54,fr575,fr2128,fr2129,fr2130,fr2131,fr123],[110,220,390,1526,118,8400,9376,1284,59,704,400,9848,220,1072,2364,5298,204,1474,215,4528,536,22,320]⟩,⟨[fr0,fr1062,fr62,fr1063,fr1064,fr8,fr29,fr1886,fr2157,fr2158,fr1123,fr2159,fr2160,fr140,fr27,fr1532,fr2136,fr2161,fr2162,fr2163,fr2164,fr2165,fr1118],[1044,70,266,414,706,1428,1176,153,81,56,1428,224,544,448,84,718,440,528,112,264,204,544,218]⟩,⟨[fr24,fr25,fr101,fr103,fr315,fr1400,fr608,fr187,fr140,fr2211,fr2212,fr2213,fr508,fr211,fr2214,fr106,fr697,fr575,fr2129,fr2215,fr2216,fr2131],[4,8,2,26,18,18,9,252,116,9,12,148,8,8,8,8,106,2,36,2,32,2]⟩,⟨[fr24,fr25,fr101,fr103,fr315,fr1400,fr608,fr187,fr140,fr2211,fr2212,fr2213,fr508,fr211,fr2214,fr106,fr697,fr145,fr2129,fr2215,fr2216,fr2131],[18,36,8,104,71,68,35,1008,460,34,48,584,36,36,36,36,426,4,132,9,128,8]⟩,⟨[fr355,fr356,fr1130,fr153,fr2372,fr2373,fr2374,fr6,fr2375,fr103,fr2376,fr2377,fr2382,fr357,fr1586,fr86,fr42,fr365,fr2383,fr119,fr2384,fr2385],[2,9,4,36,19,12,32,64,32,12,2,36,9,16,64,86,2,73,11,8,9,4]⟩,⟨[fr2,fr479,fr47,fr200,fr480,fr236,fr481,fr212,fr482,fr238,fr483,fr240,fr494,fr357,fr950,fr119,fr486,fr64,fr495,fr1919,fr2386,fr490],[7,349,63,1396,307,188,516,1032,516,188,42,1396,349,280,1032,1182,1619,654,156,161,349,84]⟩]
private theorem frk21:FQ.allOk 22 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr24,fr25,fr26,fr27,fr28,fr8,fr29,fr30,fr31,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46],[120,240,89,112,178,1008,160,197,220,197,48,600,240,89,146,12,500,216,236,48,128,152,6,8]⟩,⟨[fr24,fr25,fr101,fr124,fr125,fr103,fr126,fr40,fr127,fr128,fr129,fr130,fr131,fr132,fr133,fr134,fr135,fr29,fr136,fr118,fr137,fr138,fr139],[28,56,90,56,509,342,1018,1932,111,111,92,2036,168,509,34,168,48,56,250,502,2088,26,72]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr254,fr255,fr10,fr11,fr256,fr13,fr257,fr258,fr94,fr40,fr259,fr147,fr260,fr261,fr100],[16,111,56,146,43,304,15,116,17,34,34,15,17,12,304,48,43,164,96,68,12,24,43,16]⟩,⟨[fr2,fr205,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr254,fr255,fr10,fr11,fr256,fr13,fr257,fr262,fr94,fr40,fr259,fr147,fr260,fr261,fr100],[56,410,196,554,172,1064,31,578,38,76,76,117,38,42,1064,168,86,488,336,152,42,84,86,56]⟩,⟨[fr270,fr271,fr272,fr273,fr102,fr215,fr274,fr106,fr275,fr276,fr110,fr277,fr278,fr279,fr280,fr281,fr282,fr283,fr6,fr211,fr284,fr285,fr286],[42,60,120,48,151,112,260,252,292,33,33,12,336,72,42,151,54,40,120,108,124,268,48]⟩,⟨[fr24,fr25,fr101,fr102,fr200,fr103,fr305,fr263,fr140,fr306,fr107,fr108,fr110,fr307,fr112,fr295,fr308,fr133,fr298,fr117,fr309,fr310,fr311,fr123],[84,168,6,34,28,138,34,4,756,23,67,318,67,36,636,168,34,11,168,576,113,76,72,50]⟩,⟨[fr24,fr25,fr101,fr315,fr263,fr212,fr213,fr316,fr215,fr317,fr318,fr218,fr319,fr320,fr321,fr133,fr322,fr323,fr324,fr140,fr221,fr136,fr265],[60,120,64,11,44,1680,445,11,445,80,1692,120,152,423,2202,1165,152,332,423,120,1269,472,84]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr370,fr371,fr372,fr373,fr374,fr375,fr119,fr376,fr6,fr377,fr212,fr86,fr336,fr378,fr379,fr380,fr381,fr382],[12,31,42,112,7,4,8,19,2,112,8,18,42,32,16,30,34,74,56,8,8,42,4]⟩,⟨[fr2,fr408,fr3,fr409,fr410,fr29,fr212,fr411,fr412,fr413,fr215,fr414,fr415,fr416,fr417,fr418,fr17,fr18,fr419,fr420,fr421,fr422,fr269],[297,69,1161,2777,1227,6156,5670,635,130,185,635,270,6156,756,1296,756,130,1681,138,146,1227,162,173]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr91,fr383,fr93,fr94,fr441,fr18,fr442,fr369,fr98,fr443,fr269],[210,750,2110,774,4176,4284,442,68,562,442,204,4176,528,387,528,68,120,680,66,64,387,12,190]⟩,⟨[fr2,fr3,fr479,fr200,fr480,fr236,fr481,fr482,fr238,fr483,fr240,fr484,fr485,fr428,fr106,fr119,fr486,fr64,fr487,fr488,fr489,fr490,fr269],[92,376,1899,2312,64,66,116,1408,66,88,2312,232,1899,232,2584,3784,3990,332,1359,232,1899,60,16]⟩,⟨[fr24,fr25,fr502,fr503,fr200,fr504,fr505,fr506,fr507,fr508,fr509,fr510,fr287,fr511,fr512,fr106,fr29,fr332,fr513,fr514,fr404,fr515,fr516],[20,40,362,14,246,110,6,246,220,40,4,181,48,4,26,40,220,314,14,724,128,181,10]⟩,⟨[fr24,fr25,fr62,fr397,fr517,fr6,fr399,fr518,fr519,fr520,fr508,fr211,fr320,fr155,fr39,fr521,fr212,fr522,fr513,fr63,fr523,fr524,fr525,fr526],[2,4,42,43,15,178,42,8,10,190,4,8,16,38,38,16,16,174,18,45,4,4,21,18]⟩,⟨[fr2,fr408,fr3,fr527,fr47,fr8,fr528,fr212,fr411,fr412,fr552,fr215,fr414,fr533,fr535,fr416,fr553,fr357,fr418,fr17,fr419,fr539,fr422],[182,460,2656,3964,924,12458,713,14364,938,1840,877,938,684,12458,11864,204,2212,2176,204,1840,920,1752,1266]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr10,fr11,fr90,fr13,fr91,fr383,fr94,fr106,fr441,fr147,fr18,fr636,fr442,fr98,fr100,fr269],[90,342,655,262,1836,1512,276,356,131,276,72,1836,288,131,932,576,356,108,283,144,178,131,232,18]⟩,⟨[fr24,fr25,fr101,fr102,fr200,fr103,fr305,fr263,fr140,fr306,fr107,fr108,fr110,fr307,fr112,fr295,fr308,fr133,fr298,fr117,fr309,fr310,fr311,fr123],[84,168,6,34,28,138,34,4,756,23,67,318,67,36,636,168,34,11,168,576,113,76,72,50]⟩,⟨[fr2,fr408,fr3,fr527,fr47,fr8,fr423,fr657,fr658,fr659,fr660,fr661,fr320,fr428,fr662,fr106,fr140,fr663,fr147,fr514,fr64,fr664,fr665,fr100],[310,1548,1178,2126,62,64,2500,1286,248,10000,992,1837,1250,4484,1250,1984,2572,2558,372,7348,3676,496,289,1498]⟩,⟨[fr24,fr25,fr101,fr787,fr779,fr780,fr200,fr103,fr105,fr106,fr40,fr759,fr782,fr783,fr320,fr133,fr788,fr54,fr776,fr789,fr146,fr123],[80,160,4,556,160,169,29,124,169,672,216,32,568,169,124,164,124,8,40,36,64,52]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr305,fr149,fr140,fr141,fr790,fr143,fr791,fr320,fr133,fr323,fr792,fr117,fr793,fr794,fr795,fr796,fr617],[182,364,13,364,100,100,10,1638,202,78,1378,100,188,276,299,188,1342,117,598,400,94,156]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr103,fr305,fr140,fr141,fr790,fr143,fr791,fr320,fr133,fr323,fr792,fr117,fr797,fr794,fr795,fr796,fr617],[182,364,13,364,73,215,73,1638,220,78,1378,73,287,267,84,287,1333,117,364,292,85,156]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr212,fr187,fr847,fr848,fr211,fr849,fr729,fr39,fr850,fr851,fr745,fr852,fr735,fr853,fr854],[80,160,144,160,64,43,384,96,336,176,16,448,117,43,128,144,332,160,4,32,64,68,64]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr6,fr304,fr149,fr29,fr212,fr894,fr895,fr40,fr211,fr770,fr896,fr287,fr897,fr898,fr745,fr899,fr756,fr735,fr778],[45,90,81,90,22,30,78,33,189,80,9,252,24,43,72,43,14,303,78,26,4,14,22,36]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr51,fr52,fr55,fr690,fr493,fr975,fr258,fr357,fr976,fr58,fr140,fr969,fr147,fr169,fr64,fr495,fr496,fr977],[16,56,116,182,508,4,63,12,508,8,40,182,88,40,8,118,60,12,248,204,25,8,182]⟩,⟨[fr340,fr341,fr342,fr343,fr275,fr344,fr370,fr960,fr961,fr962,fr963,fr964,fr212,fr965,fr377,fr8,fr215,fr336,fr393,fr978,fr979,fr967,fr968],[2,24,79,66,204,14,8,21,4,204,16,66,48,8,48,26,36,95,92,16,32,16,66]⟩,⟨[fr0,fr341,fr1030,fr1031,fr1032,fr155,fr1033,fr48,fr200,fr1034,fr1035,fr1036,fr1037,fr1038,fr1039,fr1040,fr1041,fr393,fr587,fr1042,fr1043,fr1044,fr1045],[56,36,126,54,20,264,15,126,96,15,6,264,24,54,24,24,28,96,54,14,24,54,4]⟩,⟨[fr355,fr356,fr357,fr358,fr153,fr1228,fr1229,fr200,fr385,fr27,fr1230,fr387,fr1231,fr1232,fr1233,fr513,fr874,fr1234,fr61,fr1235,fr395,fr1236,fr1237],[156,45,180,22,154,60,14,28,14,60,10,180,45,28,146,10,172,55,40,86,45,20,106]⟩,⟨[fr24,fr25,fr101,fr715,fr1238,fr187,fr357,fr1239,fr1240,fr790,fr1241,fr211,fr323,fr1242,fr299,fr145,fr874,fr575,fr974,fr1243,fr1244,fr1245,fr123],[66,510,6,510,177,1656,580,189,408,36,1656,504,78,504,378,268,2252,1218,1320,77,118,6,214]⟩,⟨[fr24,fr25,fr101,fr715,fr103,fr1238,fr305,fr263,fr140,fr1251,fr1252,fr357,fr42,fr1253,fr1254,fr212,fr1255,fr6,fr1256,fr145,fr1257,fr1258,fr123],[30,60,166,60,674,3024,982,56,4168,103,308,60,308,360,4168,751,982,636,7560,702,982,60,586]⟩,⟨[fr2,fr408,fr205,fr3,fr527,fr8,fr9,fr1315,fr1316,fr11,fr90,fr1317,fr1318,fr1319,fr1320,fr18,fr1321,fr1322,fr1323,fr99,fr100,fr269],[22,43,72,86,186,420,45,93,7,45,20,456,56,43,56,336,372,56,16,12,192,2]⟩,⟨[fr325,fr326,fr327,fr471,fr205,fr472,fr287,fr48,fr1324,fr1325,fr1326,fr1327,fr1328,fr275,fr1329,fr1330,fr336,fr477,fr86,fr1331,fr1332],[12,42,18,8,88,5,42,32,5,2,88,8,18,16,8,8,14,32,18,8,18]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr103,fr1238,fr263,fr187,fr1422,fr1423,fr1424,fr1404,fr211,fr1425,fr299,fr1100,fr587,fr575,fr150,fr1426,fr1427,fr1428],[336,22,170,2,170,26,59,32,552,63,126,12,552,168,168,126,18,87,406,414,20,672,2]⟩,⟨[fr0,fr341,fr193,fr1141,fr153,fr205,fr1454,fr1455,fr1456,fr1457,fr1458,fr320,fr1459,fr1460,fr1461,fr1462,fr215,fr940,fr393,fr1463,fr395,fr1464,fr1465],[8,84,14,63,612,42,36,36,36,482,14,110,110,72,366,192,36,177,32,40,14,6,114]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr1485,fr10,fr11,fr667,fr13,fr1486,fr1487,fr441,fr147,fr18,fr1488,fr1489,fr1490,fr100,fr269],[20,76,49,76,408,336,46,38,87,46,16,408,64,64,28,24,215,60,64,12,88,4]⟩,⟨[fr2,fr408,fr3,fr527,fr8,fr9,fr1315,fr1316,fr11,fr90,fr1317,fr1318,fr1491,fr1320,fr147,fr18,fr1321,fr1322,fr1323,fr99,fr100,fr269],[4272,3878,16648,46448,80472,15100,21285,5773,15100,3832,88392,11184,3878,11184,568,71168,102640,11184,9288,2072,43890,440]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr103,fr1238,fr305,fr140,fr106,fr1494,fr1424,fr143,fr1521,fr1522,fr1523,fr117,fr575,fr1500,fr1103,fr1524,fr1428,fr123],[616,130,260,50,260,290,610,996,2268,1318,145,108,2478,96,353,96,628,856,219,2096,353,14,212]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr8,fr1525,fr1526,fr11,fr1527,fr1528,fr1529,fr1530,fr1531,fr1112,fr1532,fr1533,fr1534,fr1535,fr98,fr1536,fr1361,fr1118],[13068,490,1750,5262,9744,9996,1404,1954,1404,476,9744,1232,677,1232,2008,5646,754,11560,1018,677,28,3978,294]⟩]
private theorem frk22:FQ.allOk 23 frc22=true:=by decide +kernel
private noncomputable def frc23:List FQ.C:=[⟨[fr24,fr25,fr101,fr715,fr200,fr103,fr1238,fr305,fr140,fr357,fr1580,fr632,fr1240,fr142,fr143,fr633,fr1561,fr1541,fr117,fr1547,fr800,fr1548,fr123],[720,5082,950,5082,15428,4010,495,1510,19008,8724,755,1821,1250,1252,22368,2224,2224,3642,9574,9596,4082,116,1578]⟩,⟨[fr24,fr25,fr720,fr721,fr900,fr48,fr444,fr6,fr8,fr357,fr1727,fr1728,fr1205,fr1729,fr37,fr1206,fr906,fr1730,fr745,fr1731,fr1732,fr1212],[80,160,144,160,27,315,27,336,176,16,16,448,64,27,128,64,96,332,36,32,68,64]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr212,fr187,fr357,fr847,fr848,fr849,fr729,fr850,fr851,fr514,fr745,fr852,fr735,fr853,fr854],[80,160,144,160,64,43,384,96,336,176,144,16,448,43,128,332,160,117,4,32,64,68,64]⟩,⟨[fr0,fr1089,fr25,fr720,fr1740,fr1741,fr304,fr498,fr29,fr212,fr1751,fr895,fr40,fr1743,fr1752,fr1745,fr897,fr898,fr332,fr1753,fr1749,fr1750,fr778],[46,25,50,45,50,17,84,47,105,140,5,140,42,3,40,3,197,72,12,24,7,17,20]⟩,⟨[fr0,fr1089,fr25,fr720,fr1740,fr1741,fr723,fr8,fr1758,fr498,fr212,fr187,fr1759,fr848,fr1760,fr1761,fr850,fr1762,fr1763,fr1753,fr1750,fr1764,fr1765],[108,50,100,48,100,16,39,5,39,16,336,262,16,262,39,52,204,30,96,52,16,2,54]⟩,⟨[fr0,fr1190,fr1191,fr471,fr205,fr1766,fr48,fr200,fr1767,fr29,fr1768,fr1769,fr1770,fr1771,fr1772,fr275,fr1773,fr60,fr1774,fr280,fr202,fr1775,fr1776],[36,9,9,16,16,18,20,112,16,32,16,4,112,16,9,32,24,16,84,3,90,8,16]⟩,⟨[fr0,fr1190,fr1191,fr471,fr205,fr1777,fr287,fr48,fr1778,fr8,fr1779,fr1780,fr1781,fr1782,fr1569,fr1783,fr275,fr1784,fr1785,fr1786,fr280,fr1787,fr1788],[66,3,3,16,16,18,20,112,16,32,16,4,112,16,36,3,32,24,16,108,9,8,16]⟩,⟨[fr0,fr1089,fr25,fr720,fr1740,fr900,fr48,fr444,fr498,fr6,fr1862,fr1863,fr895,fr1864,fr1865,fr1866,fr1680,fr1867,fr1868,fr1869,fr1870,fr1871,fr1872],[368,180,360,324,360,129,409,433,60,756,152,36,1008,144,129,144,216,900,364,48,104,120,40]⟩,⟨[fr0,fr1089,fr25,fr720,fr1740,fr900,fr48,fr444,fr498,fr6,fr8,fr1873,fr1728,fr1874,fr1729,fr1875,fr1876,fr1877,fr1730,fr1878,fr1879,fr1212],[64,20,40,36,40,13,61,13,52,84,16,4,112,16,13,32,16,24,100,96,52,16]⟩,⟨[fr0,fr1089,fr25,fr1090,fr86,fr1822,fr780,fr105,fr498,fr106,fr1495,fr1496,fr1880,fr783,fr1668,fr1669,fr1499,fr785,fr136,fr1881,fr1882,fr1883,fr123],[256,88,680,8,1708,680,607,607,720,584,252,48,584,607,200,104,504,236,249,720,1408,8,128]⟩,⟨[fr0,fr1089,fr25,fr1090,fr787,fr1822,fr780,fr200,fr105,fr498,fr106,fr1884,fr1514,fr782,fr1515,fr783,fr1517,fr1669,fr1881,fr1882,fr1824,fr1885,fr123],[25572,9364,18728,1554,67786,18728,25029,23761,45389,1790,113316,10180,5396,81440,1964,25029,1964,15712,22150,478,3450,530,10822]⟩,⟨[fr0,fr1062,fr62,fr1063,fr1064,fr8,fr29,fr1886,fr1106,fr1887,fr1888,fr32,fr1889,fr1890,fr1124,fr1891,fr27,fr1532,fr1892,fr1893,fr1535,fr1861,fr1118],[124,50,190,186,102,1020,840,31,128,51,268,128,40,1020,160,160,60,522,176,160,8,132,142]⟩,⟨[fr325,fr326,fr327,fr471,fr205,fr472,fr287,fr1894,fr1895,fr1896,fr1897,fr1898,fr275,fr1899,fr1900,fr336,fr1901,fr332,fr1902,fr1903,fr1904],[12,42,18,24,88,5,42,5,2,88,8,18,16,8,8,14,32,18,8,16,18]⟩,⟨[fr355,fr356,fr357,fr358,fr153,fr1228,fr1229,fr385,fr27,fr1230,fr387,fr1231,fr1232,fr1233,fr513,fr365,fr1234,fr61,fr2020,fr1235,fr395,fr1236,fr1237],[24,9,36,8,2,12,10,10,12,2,36,9,20,22,2,18,11,8,20,10,9,4,14]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr315,fr1400,fr263,fr2100,fr187,fr2101,fr2102,fr695,fr1977,fr29,fr211,fr2103,fr6,fr2104,fr17,fr697,fr1981,fr2105,fr2106],[236,118,236,60,724,509,488,884,241,1184,244,336,4080,236,30,236,118,24,236,7056,2942,846,59,56]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr1183,fr29,fr1106,fr2107,fr32,fr1889,fr1354,fr1529,fr1959,fr1531,fr106,fr1112,fr27,fr1532,fr1186,fr2108,fr1535,fr1399,fr1118],[4916,334,2618,3622,13108,562,10332,1004,799,1004,492,13108,1968,2024,1136,1664,3196,2424,8282,1645,416,1598,2024,966]⟩,⟨[fr2,fr408,fr205,fr3,fr527,fr8,fr9,fr1315,fr1316,fr11,fr90,fr1317,fr1318,fr1319,fr1320,fr18,fr1321,fr1322,fr1323,fr99,fr100,fr269],[22,43,72,86,186,420,45,93,7,45,20,456,56,43,56,336,372,56,16,12,192,2]⟩,⟨[fr2,fr3,fr479,fr200,fr2146,fr29,fr2147,fr6,fr2148,fr2149,fr2150,fr2151,fr2152,fr2153,fr106,fr1126,fr2154,fr147,fr332,fr64,fr2155,fr2156,fr568,fr100],[8,28,6,118,1,192,2,48,2,11,6,192,24,6,48,4,88,6,22,40,104,12,6,8]⟩,⟨[fr2,fr169,fr3,fr4,fr5,fr6,fr7,fr8,fr481,fr212,fr482,fr483,fr459,fr92,fr357,fr950,fr441,fr64,fr2142,fr2201,fr2122,fr432,fr2202],[12,1002,156,359,440,1240,255,412,378,188,378,72,1240,440,216,756,2,364,284,7,192,440,12]⟩,⟨[fr0,fr1062,fr202,fr1063,fr1064,fr8,fr1066,fr29,fr1886,fr212,fr2250,fr1888,fr2251,fr1890,fr2252,fr2253,fr1639,fr2254,fr1112,fr941,fr2255,fr2256,fr1118],[868,74,294,1696,914,2700,57,1722,217,760,69,259,82,2700,328,388,418,328,328,552,328,388,106]⟩,⟨[fr66,fr67,fr486,fr2257,fr123,fr148,fr29,fr212,fr2258,fr2259,fr2260,fr2261,fr2262,fr257,fr2263,fr80,fr40,fr1557,fr103,fr606,fr2264,fr2265,fr1029],[32,5,151,65,116,1,224,20,16,16,4,224,32,16,58,19,64,32,6,122,8,58,4]⟩,⟨[fr2,fr176,fr1170,fr205,fr410,fr47,fr29,fr7,fr212,fr187,fr2266,fr2267,fr415,fr1318,fr2268,fr357,fr59,fr2269,fr64,fr2270,fr2271,fr2272],[36,1124,20,138,454,44,1148,32,1176,320,80,56,1148,80,237,160,228,80,12,80,217,72]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr1154,fr212,fr2279,fr140,fr1931,fr1933,fr1934,fr1424,fr1095,fr2223,fr1669,fr1670,fr2280,fr40,fr2281,fr2282,fr1945,fr1412,fr123],[3884,170,340,154,2830,958,4934,58,5124,971,479,1276,244,4934,340,2684,4522,340,340,1576,618,318,402,196]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr315,fr1400,fr187,fr140,fr106,fr2230,fr1424,fr1404,fr2032,fr2300,fr40,fr2303,fr1100,fr575,fr1823,fr2282,fr2302,fr2304,fr123],[644,110,220,10,130,594,506,1092,1260,104,65,60,1092,220,253,220,42,250,362,161,26,253,10,160]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr1154,fr212,fr187,fr2305,fr2306,fr695,fr2242,fr2307,fr320,fr2308,fr106,fr697,fr1100,fr575,fr2309,fr1981,fr2310,fr2249,fr123],[60,22,44,2,26,22,252,64,1,12,160,44,11,24,24,44,122,50,14,15,12,11,2,32]⟩,⟨[fr24,fr25,fr101,fr103,fr315,fr1400,fr187,fr608,fr140,fr106,fr2346,fr790,fr1241,fr35,fr2300,fr287,fr40,fr2303,fr2347,fr2348,fr616,fr2349,fr2350],[22,44,12,156,647,436,876,55,1512,148,78,72,876,44,140,432,44,182,264,97,192,140,12]⟩,⟨[fr2,fr3,fr479,fr47,fr200,fr480,fr236,fr481,fr212,fr482,fr238,fr483,fr240,fr484,fr485,fr357,fr950,fr119,fr147,fr486,fr1912,fr488,fr489],[2,46,59,26,220,110,82,188,376,188,82,8,220,32,59,48,344,584,60,448,101,32,59]⟩,⟨[fr355,fr356,fr1130,fr153,fr2372,fr2373,fr2374,fr6,fr2375,fr103,fr2376,fr2377,fr2378,fr2379,fr357,fr2380,fr1586,fr86,fr365,fr378,fr84,fr119,fr2381],[30,22,8,92,15,10,20,40,20,10,2,92,8,22,16,8,40,38,59,36,18,12,22]⟩,⟨[fr2,fr4,fr5,fr6,fr7,fr236,fr481,fr212,fr482,fr238,fr483,fr459,fr2115,fr258,fr40,fr950,fr119,fr147,fr169,fr64,fr1919,fr2116,fr2119,fr100],[8,46,50,236,21,22,44,136,44,22,6,236,24,50,48,88,50,6,117,84,28,12,50,8]⟩,⟨[fr24,fr25,fr101,fr200,fr103,fr315,fr1400,fr187,fr357,fr2211,fr2392,fr316,fr610,fr2393,fr35,fr1572,fr38,fr40,fr299,fr2394,fr2395,fr2396,fr2397,fr123],[720,5082,950,15428,4010,495,1510,19008,3642,755,1821,1250,1252,22368,5082,2224,2224,5082,3642,9574,4514,4082,116,1578]⟩,⟨[fr0,fr1089,fr25,fr26,fr287,fr103,fr2403,fr2217,fr2404,fr212,fr2405,fr2406,fr215,fr2407,fr294,fr2408,fr1996,fr2409,fr1678,fr298,fr299,fr128,fr1683,fr1758],[92,40,164,101,56,48,158,26,44,224,21,42,21,8,224,32,132,101,38,164,52,72,180,6]⟩,⟨[fr0,fr1089,fr25,fr26,fr287,fr103,fr288,fr6,fr2410,fr29,fr2411,fr2412,fr2413,fr2414,fr1964,fr2415,fr2416,fr82,fr1099,fr300,fr110,fr1683,fr2417,fr457],[696,120,392,67,203,112,179,704,212,152,56,76,48,600,392,67,144,392,152,460,48,136,8,152]⟩]
private theorem frk23:FQ.allOk 23 frc23=true:=by decide +kernel
private noncomputable def frc24:List FQ.C:=[⟨[fr66,fr67,fr68,fr69,fr70,fr71,fr72,fr32,fr73,fr74,fr75,fr76,fr77,fr78,fr79,fr80,fr81,fr82,fr83,fr84,fr85,fr27,fr86,fr87,fr88],[32,8,66,249,212,410,426,212,48,584,32,66,146,200,1108,104,146,32,852,696,166,136,879,128,8]⟩,⟨[fr66,fr67,fr68,fr147,fr148,fr69,fr70,fr71,fr72,fr32,fr73,fr74,fr75,fr76,fr77,fr78,fr79,fr80,fr81,fr82,fr83,fr84,fr27,fr86,fr88],[64,16,215,90,256,619,417,1062,1094,417,96,1168,64,215,292,144,2188,118,292,64,2188,2360,182,2287,16]⟩,⟨[fr24,fr25,fr26,fr287,fr103,fr288,fr289,fr290,fr291,fr292,fr11,fr293,fr294,fr295,fr296,fr297,fr298,fr299,fr119,fr300,fr128,fr301,fr302,fr303,fr304],[72,424,93,117,96,93,20,120,216,140,120,24,432,424,93,16,424,280,56,268,24,124,208,48,28]⟩,⟨[fr2,fr408,fr3,fr480,fr8,fr9,fr254,fr541,fr542,fr11,fr543,fr544,fr545,fr546,fr547,fr417,fr548,fr94,fr40,fr147,fr549,fr550,fr551,fr269],[374,3558,2882,799,5982,2878,488,6036,1917,2878,650,14232,976,9513,336,3558,336,7012,2858,1030,976,1080,644,1914]⟩,⟨[fr2,fr3,fr479,fr47,fr200,fr480,fr8,fr9,fr254,fr255,fr11,fr256,fr563,fr564,fr546,fr485,fr77,fr357,fr94,fr64,fr565,fr566,fr567,fr568,fr569],[1373,6409,10129,611,38838,1052,26686,1040,1340,1340,1040,1526,38838,2680,23414,10129,676,1224,2680,5726,676,338,2680,10129,1374]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr578,fr579,fr580,fr581,fr27,fr582,fr583,fr584,fr585,fr586,fr392,fr187,fr587,fr42,fr336,fr588,fr589,fr590,fr591],[12,37,34,104,7,4,4,8,13,4,2,104,8,34,4,16,18,10,18,52,48,8,8,34]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr89,fr255,fr11,fr256,fr13,fr257,fr258,fr94,fr40,fr106,fr630,fr147,fr64,fr260,fr631,fr261,fr100,fr269],[225,855,2230,1115,5418,2952,552,706,207,552,180,5418,720,1115,2146,1440,414,706,270,828,360,353,1115,488,45]⟩,⟨[fr24,fr25,fr101,fr102,fr200,fr103,fr104,fr140,fr106,fr141,fr632,fr142,fr143,fr144,fr633,fr114,fr77,fr39,fr634,fr82,fr40,fr117,fr635,fr146,fr123],[60,120,119,411,319,547,822,2226,1652,186,126,130,2832,120,292,411,202,770,202,704,252,986,146,114,49]⟩,⟨[fr24,fr25,fr26,fr287,fr103,fr288,fr289,fr29,fr645,fr646,fr647,fr32,fr648,fr649,fr295,fr296,fr298,fr106,fr650,fr128,fr651,fr301,fr302,fr652,fr304],[408,816,237,293,544,237,184,1912,248,1264,236,248,136,2448,816,237,816,472,2076,136,80,316,576,272,88]⟩,⟨[fr24,fr25,fr699,fr155,fr27,fr700,fr289,fr29,fr212,fr701,fr702,fr703,fr215,fr704,fr705,fr706,fr200,fr297,fr707,fr110,fr708,fr709,fr710,fr711],[20,56,56,32,24,36,16,180,52,18,8,29,18,4,180,16,7,16,56,36,68,72,72,16]⟩,⟨[fr24,fr25,fr101,fr486,fr715,fr738,fr739,fr740,fr82,fr298,fr741,fr742,fr743,fr77,fr133,fr39,fr135,fr744,fr117,fr745,fr310,fr746,fr123],[11,22,1,21,22,12,3,3,63,34,3,82,3,12,17,6,17,12,86,4,6,12,9]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr238,fr29,fr747,fr748,fr211,fr749,fr77,fr750,fr751,fr752,fr287,fr753,fr754,fr755,fr745,fr756,fr735,fr757],[20,40,36,40,8,13,60,84,4,112,3,13,52,32,36,52,8,80,16,16,12,8,8,16]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr238,fr29,fr747,fr748,fr211,fr749,fr77,fr750,fr751,fr752,fr287,fr753,fr765,fr755,fr745,fr756,fr735,fr757],[20,40,36,40,8,13,60,84,4,112,3,13,52,32,20,52,8,80,16,16,12,8,8,16]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr766,fr767,fr187,fr768,fr769,fr727,fr77,fr770,fr730,fr771,fr772,fr773,fr774,fr775,fr776,fr735,fr777,fr778],[10,20,18,20,4,3,18,42,2,56,4,22,16,4,6,22,64,18,6,5,4,5,2]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr767,fr187,fr140,fr810,fr811,fr812,fr77,fr813,fr814,fr39,fr815,fr816,fr817,fr745,fr735,fr818],[100,200,96,200,32,33,85,88,33,672,44,32,524,33,120,192,16,240,120,468,108,44,32,4]⟩,⟨[fr270,fr271,fr272,fr819,fr820,fr68,fr498,fr193,fr340,fr29,fr821,fr822,fr823,fr824,fr825,fr282,fr826,fr827,fr828,fr110,fr829,fr830,fr831,fr832],[4,20,56,56,56,15,99,11,12,52,8,4,112,16,15,28,24,104,68,36,16,8,16,24]⟩,⟨[fr24,fr25,fr833,fr834,fr835,fr836,fr155,fr32,fr837,fr140,fr106,fr838,fr839,fr840,fr77,fr813,fr841,fr39,fr842,fr211,fr843,fr844,fr845,fr846],[50,100,234,100,16,75,101,44,75,336,22,16,262,75,60,96,8,120,60,48,54,22,16,2]⟩,⟨[fr270,fr271,fr272,fr486,fr855,fr856,fr498,fr193,fr340,fr212,fr857,fr858,fr859,fr860,fr861,fr282,fr862,fr827,fr863,fr819,fr864,fr831,fr865,fr866],[4,20,56,36,56,15,99,11,12,52,8,4,112,16,15,28,24,72,68,56,8,16,24,16]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr212,fr867,fr868,fr849,fr77,fr770,fr814,fr752,fr287,fr876,fr877,fr878,fr879,fr745,fr756,fr735,fr880],[5,10,9,10,2,3,9,4,21,1,28,3,3,8,5,3,2,21,3,20,4,3,2,2,1]⟩,⟨[fr270,fr271,fr272,fr486,fr855,fr882,fr498,fr193,fr140,fr883,fr884,fr885,fr77,fr282,fr886,fr827,fr887,fr888,fr889,fr890,fr891,fr892,fr893,fr866],[6,30,60,54,60,11,36,30,126,6,168,13,41,42,13,20,41,186,36,10,10,1,11,14]⟩,⟨[fr24,fr25,fr101,fr86,fr779,fr780,fr105,fr149,fr106,fr40,fr781,fr556,fr782,fr717,fr783,fr323,fr39,fr785,fr54,fr575,fr914,fr719,fr915,fr123],[18,204,48,788,204,197,197,168,546,863,84,42,1283,168,197,204,372,573,90,203,84,168,105,24]⟩,⟨[fr24,fr25,fr833,fr834,fr835,fr836,fr155,fr32,fr837,fr140,fr106,fr838,fr839,fr840,fr77,fr813,fr841,fr842,fr211,fr844,fr845,fr916,fr846,fr917],[136,272,672,272,32,219,247,100,219,924,212,44,740,219,132,264,52,132,108,68,32,24,4,132]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr205,fr923,fr924,fr925,fr926,fr103,fr927,fr928,fr929,fr930,fr931,fr513,fr336,fr404,fr932,fr933,fr934,fr935,fr936],[12,46,22,116,7,26,6,4,4,2,6,2,116,8,22,16,18,21,60,8,24,24,8,22]⟩,⟨[fr325,fr326,fr327,fr275,fr328,fr205,fr923,fr924,fr925,fr926,fr103,fr927,fr928,fr929,fr930,fr931,fr513,fr336,fr404,fr945,fr933,fr934,fr935,fr936],[12,46,22,116,7,26,6,4,4,2,6,2,116,8,22,16,18,21,60,8,24,8,8,22]⟩,⟨[fr0,fr1062,fr1063,fr1064,fr1065,fr8,fr1066,fr29,fr212,fr1067,fr215,fr1068,fr1069,fr1070,fr1071,fr1072,fr1073,fr1074,fr27,fr1075,fr720,fr1076,fr1077,fr1078],[72,78,1380,621,118,2308,64,1848,1408,158,158,88,2308,352,621,352,352,40,324,691,450,18,352,621]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr212,fr1092,fr1093,fr1094,fr1095,fr1096,fr1097,fr1098,fr1099,fr1100,fr54,fr575,fr1101,fr150,fr1102,fr1103,fr1104,fr1105,fr123],[116,12,66,2,66,582,21,168,4,582,16,22,16,42,50,24,474,89,304,56,82,16,32,42]⟩,⟨[fr0,fr1062,fr62,fr1063,fr1064,fr8,fr29,fr1106,fr32,fr1107,fr1108,fr1109,fr1110,fr1111,fr1112,fr1074,fr27,fr1113,fr1114,fr1076,fr1115,fr1116,fr1117,fr1118],[236,70,266,593,385,1428,1176,284,284,56,1428,224,385,224,224,406,84,163,613,59,224,448,385,462]⟩,⟨[fr24,fr25,fr699,fr147,fr287,fr357,fr1201,fr1202,fr1203,fr1204,fr1205,fr320,fr1206,fr1207,fr1208,fr63,fr1209,fr1210,fr404,fr119,fr341,fr776,fr1211,fr1212],[10,120,120,12,352,104,50,87,2,352,8,120,8,120,100,158,68,584,296,18,282,29,52,60]⟩,⟨[fr24,fr25,fr699,fr147,fr1046,fr1047,fr8,fr29,fr212,fr1274,fr357,fr215,fr1275,fr1276,fr1277,fr1054,fr881,fr110,fr588,fr1057,fr1278,fr1279,fr1280,fr1281],[780,1560,1560,728,1851,1116,4672,6552,2476,388,1052,388,312,4672,1116,1758,676,312,772,127,125,988,1116,52]⟩,⟨[fr2,fr408,fr3,fr409,fr410,fr29,fr212,fr411,fr1308,fr413,fr215,fr1309,fr415,fr1310,fr417,fr1311,fr147,fr18,fr1312,fr1313,fr1314,fr100,fr269],[10,7,38,35,38,204,168,23,19,40,23,8,204,32,7,32,12,111,16,32,6,44,2]⟩,⟨[fr0,fr1062,fr62,fr1160,fr1376,fr8,fr1377,fr1378,fr1379,fr1380,fr1381,fr1382,fr1383,fr1384,fr60,fr1385,fr27,fr486,fr1075,fr1386,fr1387,fr1388,fr1389,fr1118],[2036,130,926,1977,642,5492,924,249,924,176,4668,704,1479,704,1848,2696,804,2693,2299,1942,2676,704,1479,314]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr103,fr1238,fr305,fr140,fr1494,fr1495,fr1423,fr1496,fr1497,fr77,fr1498,fr1499,fr575,fr150,fr1500,fr1103,fr826,fr1411,fr123],[1664,66,510,6,510,78,177,150,1888,75,189,408,36,1888,436,436,378,1450,1324,52,68,2344,6,96]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr1238,fr305,fr140,fr106,fr1513,fr1423,fr1514,fr1497,fr1515,fr1516,fr1517,fr117,fr575,fr169,fr1500,fr1518,fr1519,fr1520,fr123],[10020,172,344,1422,344,19562,12646,37516,30660,95,2518,1460,37516,3536,6228,3536,628,8408,5226,2591,190,6228,96,1094]⟩,⟨[fr24,fr25,fr101,fr715,fr103,fr1238,fr305,fr140,fr357,fr1543,fr758,fr759,fr1544,fr1522,fr77,fr1545,fr1541,fr587,fr575,fr1546,fr1547,fr1257,fr1548,fr123],[22,170,2,170,26,59,424,50,92,25,63,12,562,187,78,78,126,562,416,102,652,187,2,32]⟩,⟨[fr24,fr25,fr101,fr715,fr200,fr103,fr1238,fr305,fr140,fr106,fr1559,fr107,fr1240,fr110,fr759,fr1254,fr633,fr1560,fr1561,fr118,fr1562,fr1548,fr223,fr123],[4,8,134,8,223,482,1168,549,2684,2772,2,211,72,211,132,2684,336,549,336,664,549,8,10,86]⟩,⟨[fr24,fr25,fr101,fr486,fr715,fr200,fr103,fr1238,fr305,fr140,fr106,fr107,fr357,fr1240,fr110,fr759,fr1254,fr633,fr1516,fr1561,fr117,fr118,fr1562,fr123],[12,24,32,60,24,98,136,355,126,720,588,70,24,103,70,28,720,112,63,112,24,129,63,16]⟩]
private theorem frk24:FQ.allOk 24 frc24=true:=by decide +kernel
private noncomputable def frc25:List FQ.C:=[⟨[fr66,fr67,fr1017,fr1621,fr1622,fr140,fr106,fr1021,fr29,fr1623,fr1624,fr1625,fr1626,fr1627,fr153,fr80,fr1628,fr83,fr1437,fr1578,fr27,fr1629,fr1630,fr1631],[6,3,6,16,32,22,80,2,16,5,2,50,8,16,32,9,8,10,4,20,16,4,8,1]⟩,⟨[fr0,fr1062,fr1632,fr102,fr837,fr1065,fr140,fr1633,fr1634,fr1635,fr1636,fr1637,fr1638,fr77,fr287,fr1639,fr1640,fr1641,fr61,fr1642,fr1643,fr1644,fr1645,fr1118],[70,107,26,111,579,248,871,113,113,63,1550,226,111,141,75,271,141,1091,579,74,126,252,493,176]⟩,⟨[fr0,fr1089,fr25,fr1261,fr26,fr1046,fr1047,fr498,fr1673,fr1674,fr1675,fr34,fr1676,fr1677,fr1678,fr1679,fr1680,fr1681,fr103,fr110,fr1682,fr1683,fr1684,fr1685],[832,120,492,492,645,474,56,87,28,126,24,672,96,645,360,96,144,252,7,216,788,1416,224,320]⟩,⟨[fr0,fr1089,fr25,fr720,fr1740,fr1741,fr723,fr8,fr11,fr212,fr187,fr1742,fr848,fr1743,fr870,fr1744,fr1745,fr1746,fr1747,fr874,fr1748,fr1749,fr1750,fr854],[184,100,200,180,200,68,197,452,432,420,560,20,560,12,197,160,12,188,500,303,96,28,68,80]⟩,⟨[fr0,fr1089,fr25,fr1090,fr486,fr1091,fr1501,fr739,fr740,fr498,fr82,fr1754,fr742,fr1755,fr1756,fr1668,fr1757,fr1669,fr117,fr118,fr137,fr1748,fr1509,fr123],[678,245,490,25,471,490,138,219,219,138,1449,69,1882,138,219,377,138,389,1496,79,1882,292,138,201]⟩,⟨[fr0,fr1062,fr63,fr68,fr1789,fr212,fr187,fr1790,fr1791,fr1792,fr1793,fr39,fr1794,fr1795,fr1639,fr1796,fr1797,fr1798,fr147,fr27,fr1076,fr1799,fr1800,fr1361],[48,8,21,15,15,118,248,2,2,6,152,48,24,15,28,24,4,128,75,6,13,12,24,8]⟩,⟨[fr2,fr4,fr5,fr47,fr6,fr7,fr8,fr29,fr1414,fr32,fr1915,fr1916,fr1917,fr258,fr357,fr1918,fr630,fr147,fr169,fr487,fr1919,fr1920,fr1921],[16,282,127,24,472,13,378,288,32,32,18,472,72,127,16,72,72,66,11,141,92,72,127]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr1154,fr212,fr1931,fr1932,fr1933,fr1934,fr513,fr1935,fr1936,fr1937,fr1938,fr1939,fr118,fr1940,fr1941,fr1942,fr1943,fr1944,fr1945,fr123],[10412,48,96,2722,10706,15366,52332,2579,11344,7683,10262,11344,2492,56712,6920,48,6920,42168,68176,24,6824,2272,16008,1524,16286]⟩,⟨[fr0,fr1089,fr25,fr1090,fr102,fr103,fr104,fr105,fr106,fr1993,fr1994,fr110,fr1995,fr112,fr1996,fr1405,fr1997,fr1407,fr117,fr118,fr1103,fr1998,fr1999,fr1412,fr123],[512,256,512,34,275,482,267,566,2604,359,283,359,124,2264,512,40,275,296,780,1065,384,128,228,40,166]⟩,⟨[fr355,fr356,fr357,fr358,fr153,fr1228,fr1229,fr385,fr27,fr1230,fr387,fr2014,fr2015,fr2016,fr1232,fr1233,fr365,fr393,fr119,fr61,fr2017,fr2018,fr2019,fr1237],[24,11,46,3,17,5,1,1,5,1,46,4,11,4,2,9,7,18,9,6,2,1,11,5]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr1154,fr263,fr2030,fr1422,fr1423,fr1424,fr2031,fr2032,fr320,fr1938,fr2033,fr299,fr119,fr136,fr587,fr575,fr150,fr2034,fr1941,fr2035],[2640,22,576,2,26,18,32,9,266,205,12,844,576,842,288,842,532,812,20,196,698,1244,2596,144,2]⟩,⟨[fr66,fr67,fr2021,fr148,fr2042,fr29,fr212,fr71,fr140,fr2043,fr2044,fr2045,fr2046,fr2047,fr320,fr153,fr2048,fr2049,fr1557,fr2050,fr103,fr332,fr204,fr2051,fr2052],[280,6,210,206,169,1688,236,26,52,105,166,112,2004,280,232,428,140,232,332,1772,76,402,442,70,224]⟩,⟨[fr66,fr150,fr1191,fr2069,fr205,fr155,fr2070,fr2071,fr2072,fr2073,fr2074,fr320,fr48,fr2075,fr2076,fr2077,fr2078,fr280,fr215,fr1919,fr2079,fr2080,fr2081,fr2082],[392,560,246,300,4256,2280,123,196,240,3000,392,314,548,196,314,392,2582,26,240,777,64,98,760,40]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr254,fr187,fr1905,fr11,fr1906,fr13,fr258,fr357,fr1910,fr147,fr169,fr64,fr2121,fr2122,fr261,fr2123],[1,223,570,381,1588,370,634,158,504,1008,504,158,96,1588,381,408,1008,90,1302,390,8,301,381,16]⟩,⟨[fr2,fr408,fr3,fr409,fr410,fr29,fr212,fr411,fr1308,fr413,fr215,fr1309,fr415,fr1310,fr417,fr1311,fr147,fr18,fr1312,fr1313,fr1314,fr100,fr269],[10,7,38,35,38,204,168,23,19,40,23,8,204,32,7,32,12,111,16,32,6,44,2]⟩,⟨[fr0,fr1062,fr62,fr1063,fr1064,fr8,fr1066,fr1377,fr1379,fr1380,fr2166,fr1529,fr1110,fr287,fr106,fr60,fr1112,fr63,fr1114,fr2167,fr2168,fr2169,fr1116,fr2170,fr1118],[320,96,240,306,599,1376,95,294,294,56,1376,224,599,72,448,588,224,499,319,678,112,112,224,599,160]⟩,⟨[fr2,fr4,fr5,fr6,fr7,fr51,fr29,fr52,fr55,fr690,fr2171,fr92,fr106,fr60,fr441,fr169,fr64,fr1919,fr2172,fr2173,fr2174,fr2175,fr970,fr2176,fr269],[490,3172,4674,14628,1071,2247,978,2247,428,14628,1256,4674,2512,4494,291,6375,5391,1660,3014,628,155,310,4674,19,457]⟩,⟨[fr0,fr974,fr150,fr2053,fr1217,fr205,fr2054,fr287,fr48,fr2188,fr2189,fr2190,fr2191,fr1874,fr2192,fr140,fr106,fr2193,fr2194,fr2195,fr2196,fr2197,fr2198,fr2199,fr2200],[332,2022,2708,10643,3594,13952,1447,19214,12252,184,184,950,13952,536,3594,4608,1072,368,2870,886,268,1503,3120,3594,136]⟩,⟨[fr2,fr176,fr3,fr5,fr6,fr7,fr8,fr29,fr1414,fr2203,fr2204,fr32,fr2205,fr2095,fr258,fr357,fr57,fr1797,fr630,fr2206,fr2207,fr2208,fr2209,fr2210],[28,1551,364,524,2044,195,3200,1308,78,82,82,78,168,2044,524,100,202,164,178,82,103,448,524,28]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr315,fr1400,fr187,fr1985,fr140,fr2240,fr2241,fr2213,fr2242,fr2243,fr2244,fr2245,fr2246,fr697,fr575,fr1981,fr2247,fr2248,fr2249,fr123],[988,102,204,22,166,425,598,1428,196,464,115,68,1256,172,32,184,102,32,364,326,914,51,184,10,156]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr315,fr1400,fr263,fr187,fr1985,fr140,fr2240,fr2241,fr2213,fr2242,fr2300,fr320,fr287,fr2245,fr2301,fr697,fr1981,fr2247,fr2302,fr2249],[564,110,220,10,130,219,260,160,1260,86,210,43,60,730,220,87,44,8,110,44,446,230,55,87,10]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr8,fr481,fr212,fr2332,fr2333,fr2334,fr459,fr2115,fr262,fr357,fr155,fr40,fr950,fr630,fr969,fr2335,fr2116,fr631,fr369,fr2119],[58,146,267,316,836,466,62,156,73,62,34,836,136,85,544,42,272,124,210,514,240,68,105,38,85]⟩,⟨[fr66,fr67,fr147,fr2021,fr8,fr29,fr2336,fr187,fr2337,fr2338,fr2339,fr2340,fr2341,fr2342,fr2343,fr153,fr2344,fr48,fr40,fr1557,fr2050,fr1578,fr2161,fr2345,fr2138],[24,116,280,350,802,328,134,292,140,146,66,1616,24,264,35,844,264,102,24,292,808,902,808,84,35]⟩,⟨[fr2,fr3,fr479,fr200,fr480,fr236,fr481,fr212,fr482,fr238,fr483,fr240,fr484,fr2387,fr2388,fr40,fr950,fr119,fr486,fr1912,fr2389,fr488,fr1930,fr490,fr269],[138,564,626,2970,985,988,1952,4544,1952,988,132,2970,28,320,626,640,3876,5036,4207,954,160,28,626,90,24]⟩]
private theorem frk25:FQ.allOk 24 frc25=true:=by decide +kernel
private noncomputable def frc26:List FQ.C:=[⟨[fr24,fr25,fr101,fr102,fr103,fr104,fr105,fr106,fr107,fr108,fr109,fr110,fr111,fr112,fr113,fr114,fr115,fr39,fr116,fr117,fr118,fr119,fr120,fr121,fr122,fr123],[28,58,2,12,46,24,118,248,82,116,1,82,12,212,58,12,58,60,2,164,32,118,10,29,24,8]⟩,⟨[fr270,fr271,fr272,fr273,fr102,fr215,fr274,fr106,fr276,fr434,fr435,fr110,fr436,fr437,fr279,fr280,fr281,fr115,fr282,fr6,fr82,fr320,fr285,fr438,fr439,fr440],[267,260,520,208,726,312,1185,268,243,182,206,243,52,1456,312,267,726,182,70,338,412,468,1448,91,12,220]⟩,⟨[fr24,fr25,fr26,fr27,fr444,fr6,fr445,fr446,fr447,fr11,fr448,fr449,fr144,fr450,fr77,fr451,fr452,fr453,fr82,fr454,fr103,fr110,fr302,fr455,fr456,fr457],[192,384,9,256,9,1344,36,208,352,208,64,1152,384,9,112,208,104,112,176,1140,135,64,136,52,128,128]⟩,⟨[fr2,fr408,fr3,fr527,fr47,fr8,fr528,fr212,fr411,fr529,fr530,fr531,fr215,fr532,fr533,fr534,fr535,fr536,fr357,fr17,fr64,fr537,fr538,fr539,fr540],[952,169,4706,7050,546,27730,934,19104,897,1146,676,1146,897,1128,27730,2292,17240,7219,732,2968,3600,2292,338,7050,1110]⟩,⟨[fr24,fr25,fr101,fr102,fr103,fr305,fr263,fr554,fr106,fr40,fr127,fr555,fr128,fr556,fr557,fr558,fr295,fr559,fr77,fr560,fr39,fr561,fr298,fr562,fr311,fr123],[792,1584,57,1453,1311,1453,512,3,7182,558,1201,2282,1201,342,6042,5821,1584,1453,230,698,886,230,188,349,684,1]⟩,⟨[fr24,fr25,fr101,fr715,fr102,fr103,fr104,fr263,fr140,fr106,fr107,fr716,fr110,fr307,fr143,fr717,fr114,fr115,fr39,fr718,fr117,fr54,fr310,fr719],[1,6,1,6,7,5,14,1,13,14,1,2,1,1,26,4,7,3,10,3,3,3,2,4]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr238,fr724,fr187,fr725,fr726,fr727,fr728,fr115,fr729,fr730,fr39,fr731,fr732,fr733,fr301,fr734,fr735,fr736,fr737],[3730,7460,5958,7460,2287,1338,4332,1338,17934,854,20564,265,1338,6619,6256,265,6796,6619,19840,3236,1784,867,2287,1478,36]⟩,⟨[fr24,fr25,fr101,fr486,fr715,fr102,fr103,fr305,fr263,fr554,fr106,fr758,fr759,fr760,fr761,fr559,fr115,fr323,fr39,fr613,fr762,fr119,fr310,fr763,fr764],[24,152,26,78,152,188,106,188,26,1,338,52,26,676,104,188,210,507,256,483,210,755,52,104,41]⟩,⟨[fr24,fr25,fr101,fr86,fr779,fr780,fr103,fr105,fr263,fr106,fr40,fr781,fr556,fr782,fr717,fr783,fr115,fr133,fr323,fr39,fr784,fr785,fr54,fr786,fr719],[14,68,9,120,68,30,14,30,13,130,46,20,10,262,40,30,54,4,37,108,54,176,36,20,40]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr212,fr867,fr868,fr869,fr870,fr115,fr770,fr871,fr814,fr39,fr872,fr873,fr874,fr301,fr735,fr875],[20,40,36,40,8,31,124,120,84,4,112,8,31,28,32,8,4,8,28,100,69,8,8,16]⟩,⟨[fr24,fr25,fr720,fr721,fr722,fr723,fr8,fr11,fr212,fr867,fr868,fr869,fr870,fr115,fr871,fr814,fr39,fr872,fr876,fr873,fr881,fr301,fr735,fr875],[5,10,9,10,2,2,8,7,21,1,28,2,2,7,2,1,2,7,23,2,8,2,2,4]⟩,⟨[fr0,fr1062,fr1063,fr1064,fr8,fr29,fr1119,fr1120,fr1121,fr1122,fr1123,fr1124,fr1071,fr1125,fr1126,fr1073,fr1074,fr941,fr1113,fr720,fr1076,fr1127,fr1128,fr1129,fr1118],[368,24,73,182,732,272,16,16,9,16,732,64,182,64,32,64,88,332,103,72,100,64,128,182,120]⟩,⟨[fr0,fr1062,fr62,fr1160,fr6,fr1183,fr29,fr212,fr1351,fr1352,fr1353,fr1354,fr1096,fr1355,fr1356,fr259,fr1357,fr27,fr332,fr941,fr1113,fr1358,fr1359,fr1360,fr1361],[24,4,14,59,188,4,27,48,9,9,3,188,12,59,12,18,12,3,109,112,30,21,12,59,4]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr103,fr1400,fr187,fr140,fr1401,fr1402,fr42,fr1403,fr1404,fr1405,fr1406,fr1407,fr117,fr118,fr1408,fr1409,fr1410,fr1411,fr1412,fr123],[13396,1376,2752,526,2752,3058,6670,17104,23940,3612,2668,3612,1140,17104,1008,1334,1008,5202,9157,16148,1299,1334,148,2266,2242]⟩,⟨[fr66,fr67,fr1017,fr147,fr1429,fr187,fr1430,fr106,fr1431,fr1021,fr1432,fr110,fr1433,fr1434,fr1435,fr1436,fr1437,fr1438,fr119,fr1439,fr1440,fr1441,fr1442,fr1443,fr1444],[572,20,572,260,803,1460,282,152,198,344,630,198,120,1460,803,1260,628,500,1536,571,916,38,803,20,320]⟩,⟨[fr0,fr1333,fr1334,fr1335,fr1336,fr187,fr1337,fr1338,fr1445,fr1446,fr1341,fr1447,fr77,fr1448,fr1449,fr1346,fr1450,fr119,fr973,fr202,fr1348,fr1451,fr1452,fr1453,fr527],[106,82,2,82,120,258,22,22,63,12,258,120,21,21,126,59,50,191,112,26,115,84,120,2,32]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr1501,fr103,fr126,fr740,fr82,fr298,fr1502,fr1503,fr1504,fr1505,fr1506,fr1507,fr117,fr1508,fr1102,fr1509,fr1510,fr1511,fr1512,fr123],[5788,44,88,704,88,404,2552,9153,6780,14212,14784,2108,704,14212,1356,3390,1356,1098,2956,1469,404,527,3390,44,484]⟩,⟨[fr0,fr1089,fr25,fr1090,fr1091,fr103,fr1238,fr305,fr263,fr140,fr1539,fr1514,fr1497,fr1522,fr77,fr287,fr1540,fr1541,fr587,fr575,fr1542,fr1103,fr1451,fr1524,fr1520],[120,22,170,2,170,26,59,324,32,462,63,12,462,162,78,36,78,126,537,316,52,90,312,162,2]⟩,⟨[fr66,fr67,fr1017,fr147,fr1429,fr187,fr1430,fr1563,fr1021,fr29,fr1564,fr42,fr1565,fr1434,fr1566,fr1435,fr1567,fr1568,fr1569,fr119,fr587,fr606,fr1442,fr1570,fr1444],[4,64,4,232,2068,3204,443,545,882,1772,884,545,64,3204,160,777,160,1768,2192,2883,1291,1912,777,4,44]⟩,⟨[fr66,fr67,fr1017,fr287,fr147,fr1429,fr187,fr1430,fr1563,fr1021,fr29,fr1564,fr42,fr1565,fr1434,fr1566,fr1435,fr153,fr1567,fr1568,fr1569,fr119,fr1578,fr1442,fr1570],[4,196,4,341,628,805,3492,1103,177,2290,4588,2292,177,152,3492,512,805,4904,512,4584,5976,4919,2672,805,4]⟩,⟨[fr66,fr67,fr486,fr1801,fr1802,fr147,fr1803,fr1804,fr1805,fr212,fr1806,fr1807,fr1808,fr1809,fr1810,fr115,fr1811,fr83,fr1812,fr27,fr103,fr606,fr1813,fr1814,fr1444],[680,128,2880,680,609,544,609,148,248,1856,588,112,3968,448,609,992,992,728,1444,591,240,1088,224,448,64]⟩,⟨[fr0,fr1089,fr25,fr1090,fr103,fr315,fr1400,fr187,fr140,fr1985,fr1401,fr1986,fr42,fr1987,fr1404,fr1964,fr1515,fr1988,fr1517,fr118,fr1989,fr1990,fr1991,fr1992,fr1824,fr123],[1708,300,600,518,2434,5896,3694,12564,12180,277,1260,243,1260,580,12564,600,1264,3208,1564,4020,972,150,486,3208,528,238]⟩,⟨[fr66,fr67,fr147,fr2021,fr8,fr69,fr70,fr71,fr140,fr72,fr32,fr73,fr2022,fr2023,fr75,fr2024,fr153,fr2025,fr83,fr84,fr1578,fr86,fr2026,fr2027,fr2028,fr2029],[104,30,90,174,500,137,4,294,568,346,4,20,500,80,24,174,884,52,612,964,482,759,20,26,10,174]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr236,fr481,fr212,fr482,fr238,fr483,fr459,fr2115,fr258,fr40,fr950,fr630,fr169,fr1912,fr2116,fr2117,fr2118,fr2119,fr2120,fr269],[3312,10056,17016,10657,55876,4930,10710,11928,41456,11928,10710,2272,55876,8800,10657,17600,23856,5188,19088,10109,4400,2600,5200,10657,12,4292]⟩,⟨[fr2,fr4,fr5,fr6,fr7,fr236,fr481,fr212,fr482,fr238,fr483,fr459,fr2115,fr258,fr40,fr950,fr169,fr64,fr1919,fr2116,fr2117,fr2118,fr2119,fr2120,fr100,fr269],[1252,8415,7264,34064,2686,3048,5670,17772,5670,3048,1080,34064,3216,7264,6432,11340,14171,10606,4216,1608,23,46,7264,46,814,380]⟩,⟨[fr0,fr1062,fr62,fr1063,fr1064,fr8,fr1066,fr29,fr1119,fr2132,fr2133,fr1123,fr1096,fr2134,fr2135,fr950,fr1357,fr27,fr63,fr1114,fr2136,fr2137,fr2138,fr1118],[512,64,272,498,663,1440,159,896,294,294,56,1440,224,663,224,588,224,120,755,607,550,224,663,32]⟩,⟨[fr0,fr1089,fr25,fr720,fr155,fr27,fr700,fr1064,fr2217,fr212,fr187,fr2218,fr2219,fr2220,fr2221,fr2222,fr2032,fr2223,fr2224,fr1938,fr2225,fr2226,fr708,fr2227,fr2228],[304,40,80,72,34,48,188,142,32,308,168,56,16,40,8,308,48,32,55,40,32,32,84,20,55]⟩,⟨[fr0,fr1089,fr25,fr62,fr1079,fr288,fr6,fr8,fr2288,fr2289,fr11,fr2290,fr1963,fr2032,fr2291,fr1938,fr2292,fr42,fr2293,fr2034,fr2294,fr2295,fr2296,fr2297,fr2298,fr2299],[1472,120,240,112,3,464,600,1008,258,185,258,48,600,240,47,120,116,48,539,1232,60,62,47,8,114,152]⟩]
private theorem frk26:FQ.allOk 25 frc26=true:=by decide +kernel
private noncomputable def frc27:List FQ.C:=[⟨[fr24,fr25,fr699,fr147,fr1046,fr1047,fr8,fr517,fr29,fr1048,fr32,fr1049,fr1050,fr1051,fr1052,fr1053,fr1054,fr1055,fr42,fr1056,fr1057,fr1058,fr1059,fr1060,fr1061],[6,12,12,24,72,30,112,7,84,32,32,4,112,16,30,16,28,64,36,58,3,16,32,30,48]⟩,⟨[fr0,fr1333,fr1334,fr1335,fr27,fr1336,fr187,fr1337,fr106,fr1338,fr1339,fr1340,fr1341,fr1342,fr1343,fr1344,fr1345,fr1346,fr136,fr119,fr1347,fr1348,fr1349,fr1350,fr527],[1024,996,128,996,544,1575,2880,69,1792,90,588,112,2880,448,1575,448,1176,1444,240,1759,1463,1598,448,1575,64]⟩,⟨[fr24,fr25,fr101,fr715,fr200,fr103,fr1400,fr263,fr187,fr357,fr1239,fr790,fr1241,fr1571,fr1572,fr1573,fr38,fr299,fr119,fr1210,fr1574,fr1575,fr1576,fr1577,fr1245,fr123],[102,2270,127,2270,4940,541,755,215,3018,4336,1033,170,3018,214,82,755,82,1852,562,1510,4508,214,1127,755,16,4]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr254,fr187,fr1905,fr11,fr1906,fr13,fr1907,fr1908,fr1909,fr1910,fr1911,fr62,fr169,fr1912,fr549,fr1913,fr1914,fr269],[12,36,54,54,200,17,88,45,42,84,42,45,8,200,32,54,32,84,32,65,105,91,32,20,54,16]⟩,⟨[fr2,fr3,fr479,fr47,fr200,fr6,fr236,fr481,fr212,fr1922,fr238,fr1923,fr240,fr1924,fr1925,fr1926,fr1126,fr1927,fr147,fr874,fr64,fr495,fr1928,fr1929,fr1930,fr269],[109,347,1201,453,4652,1372,246,56,112,56,246,76,4652,304,1201,304,112,304,30,2402,2742,886,304,608,1201,132]⟩,⟨[fr66,fr150,fr2053,fr1217,fr205,fr2054,fr287,fr2055,fr2056,fr29,fr2057,fr54,fr2058,fr2059,fr2060,fr2061,fr106,fr2062,fr2063,fr110,fr940,fr588,fr2064,fr2065,fr2066,fr2067,fr2068],[12,224,579,386,1590,369,640,162,498,996,504,162,96,1590,12,386,416,6,1008,96,1300,390,3,8,304,386,16]⟩,⟨[fr2,fr4,fr5,fr6,fr7,fr8,fr481,fr212,fr482,fr483,fr459,fr2139,fr2140,fr1908,fr2141,fr40,fr950,fr1911,fr169,fr64,fr1919,fr2142,fr2143,fr488,fr2144,fr2145,fr100],[1372,8401,11740,38932,2499,2344,5586,4824,5586,1064,38932,586,2998,11740,586,5996,11172,558,16404,14488,4396,6172,1499,586,11740,28,1540]⟩,⟨[fr0,fr1089,fr25,fr1090,fr787,fr780,fr103,fr105,fr263,fr106,fr40,fr82,fr2229,fr2230,fr211,fr2231,fr2232,fr2233,fr2234,fr783,fr287,fr2235,fr2236,fr575,fr2237,fr2238,fr2239],[1384,692,1384,304,8794,162,2132,3236,468,11740,11088,2592,568,1998,568,528,11740,736,648,1699,1792,692,648,1224,346,1537,732]⟩]
private theorem frk27:FQ.allOk 26 frc27=true:=by decide +kernel
private noncomputable def frc28:List FQ.C:=[⟨[fr0,fr1089,fr25,fr62,fr1079,fr288,fr6,fr1262,fr8,fr29,fr1960,fr1961,fr32,fr1962,fr1963,fr1964,fr1965,fr1966,fr106,fr1967,fr1968,fr1681,fr110,fr588,fr1969,fr1970,fr1971,fr1972],[5236,2618,8676,3472,16857,7662,18418,511,22520,9856,3742,1720,3742,1400,18418,8452,224,7662,6272,4338,224,3440,1848,50,2169,4480,7662,224]⟩]
private theorem frk28:FQ.allOk 27 frc28=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part26 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·rcases q4 with q4|q4
  ·rcases l9 with l9|l9
   ·rcases d6 with d6|d6
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 0 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f21 frk18 0 ⟨F,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,j8,plusaug31,pluscross67,q,q4,s3,score61,trivial⟩
       ·exact FQ.f23 frk22 0 ⟨B,C,L,N,Q,a4,b0,b1,b4,b9,bad62,c,c8,d6,e2,e9,j8,n,p,plusaug23,plusaug31,pluscross67,q4,score62,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 1 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f20 frk17 0 ⟨F,rowX63,a1,a3,b1,b2,b7,b8,b9,bad62,c,e2,j8,l9,n3,n9,plusaug20,plusaug31,plusaug89,score61,trivial⟩
       ·exact FQ.f24 frk24 0 ⟨C,F,L,a3,b1,b2,b7,b9,bad62,c,c8,d6,e0,e2,j8,l9,m4,n,n3,n9,p,plusaug20,plusaug31,pluscross67,score62,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 2 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f22 frk20 0 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,j8,plusaug31,pluscross67,q,q4,s3,score61,w,trivial⟩
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·exact FQ.f25 frk26 0 ⟨B,C,F,L,N,Q,U,a4,b1,b4,b7,b9,bad62,c,c8,d6,d7,j8,n3,p,plusaug31,plusaug42,pluscross67,q4,score61,x,trivial⟩
        ·exact FQ.f23 frk22 1 ⟨B,C,F,K,L,N,Q,a4,b1,b9,bad62,c,d2,d6,e2,e9,l9,n,plusaug20,plusaug31,plusaug42,pluscross67,score61,trivial⟩
        ·exact FQ.f22 frk20 1 ⟨B,C,F,L,N,Q,a4,b0,b1,b4,b9,bad62,c,c8,d6,j8,n,p,plusaug23,plusaug31,plusaug42,score61,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 3 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f20 frk17 1 ⟨F,rowX63,a1,a3,b1,b2,b7,b8,b9,bad62,c,e2,j8,l9,n3,n9,plusaug20,plusaug31,plusaug89,score61,trivial⟩
       ·exact FQ.f24 frk24 1 ⟨C,F,L,N,rowX63,a3,b1,b2,b7,b9,bad62,c,c8,d6,e0,e2,j8,l9,m4,n,n3,n9,plusaug20,plusaug31,score62,trivial⟩
    ·rcases pluscross67 with pluscross67|pluscross67
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 4 ⟨c,plusaug89,trivial⟩
       ·rcases I with I|I|I
        ·exact FQ.f21 frk18 1 ⟨I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,e2,e9,j8,plusaug31,pluscross67,q,q4,s3,trivial⟩
        ·exact FQ.f21 frk18 2 ⟨F,I,U,a1,a3,a4,b1,b8,b9,bad62,c,d6,e2,e9,j8,l9,plusaug31,pluscross67,q,q4,s3,score61,trivial⟩
        ·exact FQ.f21 frk18 3 ⟨F,I,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,j8,l9,plusaug31,pluscross67,q,q4,s3,score61,trivial⟩
       ·exact FQ.f22 frk20 2 ⟨B,C,N,a4,b1,b4,b9,bad62,c,c8,e0,e2,e9,j8,l9,m4,n,p,plusaug23,plusaug31,pluscross67,q4,score62,trivial⟩
      ·exact FQ.f16 frk14 0 ⟨C,U,b1,b7,b9,c8,d1,d6,j8,l9,n,n3,n9,plusaug31,s3,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 5 ⟨c,plusaug89,trivial⟩
       ·rcases I with I|I|I
        ·exact FQ.f22 frk20 3 ⟨F,I,M,N,Q,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d6,e9,j8,plusaug31,pluscross67,q,q4,s3,trivial⟩
        ·exact FQ.f21 frk18 4 ⟨F,I,U,rowX63,a1,a3,a4,b1,b8,b9,bad62,c,d6,d7,e9,l9,plusaug31,q,q4,s3,score61,trivial⟩
        ·exact FQ.f22 frk20 4 ⟨F,I,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d6,d7,e9,j8,l9,plusaug31,pluscross67,q,q4,s3,score61,trivial⟩
       ·rcases plusrootb157 with plusrootb157|plusrootb157
        ·exact FQ.f21 frk18 5 ⟨B,C,F,N,a4,b0,b1,b4,b9,bad62,c,c8,d2,e9,j8,n,p,plusaug23,plusaug31,plusrootb157,w,x,trivial⟩
        ·exact FQ.f22 frk20 5 ⟨B,C,a4,b1,b4,b9,bad62,c,c8,d7,e0,e2,l9,m4,n,p,plusaug20,plusaug23,plusrootb157,q,q4,x,trivial⟩
      ·exact FQ.f16 frk14 1 ⟨C,U,b1,b7,b9,c8,d1,d6,j8,l9,n,n3,n9,plusaug31,s3,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 6 ⟨c,plusaug89,trivial⟩
    ·exact FQ.f19 frk16 0 ⟨F,N,Q,a1,a4,b1,b8,b9,bad62,c,e9,j,l9,old62,q,q4,trivial⟩
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·exact FQ.f19 frk16 1 ⟨F,M,N,Q,a3,a4,b1,b4,b8,b9,bad62,c,j,j4,j8,l9,old62,plusrootb157,w,trivial⟩
     ·exact FQ.f22 frk20 6 ⟨B,C,N,a4,b1,b4,b9,bad62,c,c8,e0,e2,e9,j8,m4,n,p,plusaug23,plusrootb157,q4,score61,x,trivial⟩
  ·rcases c with c|c|c
   ·exact FQ.f1 frk0 7 ⟨c,plusaug89,trivial⟩
   ·rcases d6 with d6|d6
    ·exact FQ.f23 frk22 2 ⟨F,M,N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,d2,d6,j8,n,n3,plusaug23,q4,s3,w,trivial⟩
    ·exact FQ.f23 frk22 3 ⟨F,M,N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,d2,d6,j8,n,n3,plusaug23,q4,s3,w,trivial⟩
   ·rcases l9 with l9|l9
    ·exact FQ.f21 frk18 6 ⟨B,C,F,rowX63,a4,b0,b1,b4,b9,bad62,c,c8,d2,e2,j8,l9,n,p,plusaug23,q4,score61,x,trivial⟩
    ·rcases plusrootb157 with plusrootb157|plusrootb157
     ·exact FQ.f20 frk17 2 ⟨F,M,N,Q,a4,b1,b4,b8,b9,bad62,c,d2,j,j8,l9,n,plusrootb157,q4,score61,w,x,trivial⟩
     ·rcases d6 with d6|d6
      ·exact FQ.f23 frk22 4 ⟨A,B,C,K,L,N,Q,a4,b0,b1,b9,bad62,c,c8,d0,d6,e2,l9,n,plusaug23,pluscut3,plusrootb157,x,trivial⟩
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·exact FQ.f24 frk24 2 ⟨B,C,L,M,N,U,rowX63,b1,b4,b7,b9,bad62,c,c8,d6,e2,n,n3,n9,p,plusaug23,pluspolar62,plusrootb157,score61,x,trivial⟩
       ·exact FQ.f23 frk22 5 ⟨B,C,F,L,M,N,U,rowX63,a4,a9,b1,b4,b9,bad62,c,c8,d6,e2,n,p,pluspolar62.1,plusrootb157,score61,x,trivial⟩
 ·rcases q4 with q4|q4
  ·rcases r9 with r9|r9
   ·rcases e1 with e1|e1
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 8 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f19 frk16 2 ⟨F,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,j,plusaug20,plusaug89,score61,trivial⟩
     ·exact FQ.f23 frk22 6 ⟨B,C,F,Q,rowX63,a4,b1,b8,b9,bad62,c,c8,d2,e0,e1,e2,e9,j,m4,n,p,plusaug20,score61,trivial⟩
    ·rcases c1 with c1|c1|c1
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 9 ⟨c,plusaug89,trivial⟩
      ·rcases pluscross67 with pluscross67|pluscross67
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·exact FQ.f21 frk18 7 ⟨F,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,c1,d2,d6,e9,j8,plusaug31,pluscross67,q,q4,s3,trivial⟩
         ·exact FQ.f20 frk17 3 ⟨N,Q,U,a1,a3,b7,bad62,c,c1,d2,d6,e1,e9,j8,n3,n9,plusaug31,plusaug89,pluscross67,s3,trivial⟩
        ·rcases plusaug31 with plusaug31|plusaug31
         ·exact FQ.f21 frk18 8 ⟨M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,c1,d6,e2,e9,j8,plusaug31,pluscross67,q,q4,s3,trivial⟩
         ·exact FQ.f19 frk16 3 ⟨Q,U,a1,a3,a4,bad62,c,c1,d2,d6,e1,e9,j,j8,plusaug31,plusaug89,pluscross67,s3,trivial⟩
       ·rcases d6 with d6|d6
        ·rcases plusaug31 with plusaug31|plusaug31
         ·exact FQ.f22 frk20 7 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c1,d2,d6,e9,j8,plusaug31,pluscross67,q,q4,r9,s3,trivial⟩
         ·exact FQ.f23 frk22 7 ⟨N,Q,U,a1,a3,b2,b4,b7,bad62,c,c0,c1,d6,e1,j8,n3,n9,plusaug31,plusaug89,pluscross67,r,s3,w,trivial⟩
        ·rcases plusaug31 with plusaug31|plusaug31
         ·exact FQ.f22 frk20 8 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c1,d2,d6,e2,e9,j8,plusaug31,pluscross67,r9,s3,trivial⟩
         ·exact FQ.f22 frk20 9 ⟨Q,U,a1,a3,a4,b4,b7,bad62,c,c1,d2,d6,e1,e9,j,j8,n3,plusaug31,plusaug89,pluscross67,s3,w,trivial⟩
      ·exact FQ.f22 frk20 10 ⟨B,C,N,rowX63,a4,b1,b4,b9,bad62,c,c1,c8,d2,e0,e9,j8,m4,n,p,plusaug89,q4,score61,x,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases r7 with r7|r7
       ·rcases d6 with d6|d6
        ·rcases c with c|c|c
         ·exact FQ.f1 frk0 10 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f23 frk22 8 ⟨F,L,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,j8,plusaug31,r7,r9,s3,score61,x,trivial⟩
         ·rcases plusrootb157 with plusrootb157|plusrootb157
          ·exact FQ.f22 frk20 11 ⟨F,N,Q,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,j8,p,plusaug23,plusaug31,plusrootb157,r9,s3,score61,x,trivial⟩
          ·exact FQ.f25 frk26 1 ⟨A,B,C,K,L,N,Q,a4,b1,b4,b7,b9,bad62,c,c8,d0,d6,d7,e2,n,n3,plusaug23,plusrootb157,q4,r9,x,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f1 frk0 11 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f23 frk22 9 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,j8,p,plusaug31,r7,r9,s3,score62,x,trivial⟩
         ·rcases plusrootb157 with plusrootb157|plusrootb157
          ·exact FQ.f22 frk20 12 ⟨F,N,Q,U,a4,b1,b4,b8,b9,bad62,c,d2,d6,e9,j8,p,plusaug23,plusaug31,plusrootb157,r9,s3,x,trivial⟩
          ·exact FQ.f25 frk26 2 ⟨B,C,L,N,U,a4,a9,b1,b4,b9,bad62,c,c8,d6,e0,e2,e9,m4,n,p,plusaug20,plusaug23,plusrootb157,q4,score61,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk0 12 ⟨c,plusaug89,trivial⟩
        ·rcases d6 with d6|d6
         ·exact FQ.f21 frk18 9 ⟨F,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,score61,w,x,trivial⟩
         ·rcases I with I|I|I
          ·exact FQ.f21 frk18 10 ⟨F,I,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,x,trivial⟩
          ·exact FQ.f20 frk17 4 ⟨F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d6,d7,e1,plusaug31,q,q4,s3,score61,trivial⟩
          ·exact FQ.f21 frk18 11 ⟨F,I,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,q,q4,s3,score61,x,trivial⟩
        ·exact FQ.f21 frk18 12 ⟨B,C,F,M,N,Q,a4,b4,b8,bad62,c,c8,d7,j,p,plusaug23,plusaug31,q,q4,r7,score62,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 13 ⟨c,plusaug89,trivial⟩
       ·rcases d6 with d6|d6
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 14 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f20 frk17 5 ⟨N,Q,U,rowX63,a1,a3,b7,bad62,c,d2,d6,e1,e9,n3,n9,plusaug31,plusaug89,plusone62,s3,trivial⟩
         ·exact FQ.f23 frk22 10 ⟨F,N,U,a1,a3,b1,b2,b7,b9,bad62,c,c0,d6,j8,n3,n9,plusaug31,plusaug89,plusone62,r,s3,score61,x,trivial⟩
         ·exact FQ.f1 frk0 15 ⟨c1,plusone62,trivial⟩
         ·exact FQ.f22 frk20 13 ⟨F,N,U,rowX63,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,n9,plusaug31,plusaug89,plusone62,r,s3,score61,trivial⟩
         ·exact FQ.f3 frk4 0 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f3 frk4 1 ⟨a1,c,plusaug89,plusone62,trivial⟩
        ·exact FQ.f23 frk22 11 ⟨B,C,U,rowX63,a1,b7,bad62,c,c1,c8,d2,d6,e1,e9,j,n,n3,n9,plusaug23,plusaug31,plusaug89,s3,score61,trivial⟩
       ·exact FQ.f23 frk22 12 ⟨B,C,N,rowX63,a3,a4,b4,b7,bad62,c,c8,d7,e0,e1,j8,m4,n3,p,plusaug23,plusaug31,q,q4,r9,score61,trivial⟩
     ·rcases r7 with r7|r7
      ·rcases d6 with d6|d6
       ·rcases c with c|c|c
        ·exact FQ.f1 frk0 16 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f25 frk26 3 ⟨F,L,N,U,rowX63,a1,a3,a4,b1,b2,b4,b7,b9,bad62,c,c0,c1,d6,e1,j8,plusaug89,r,r7,s3,score61,trivial⟩
        ·exact FQ.f24 frk24 3 ⟨F,L,N,a3,a4,b1,b2,b4,b7,b9,bad62,c,c0,c1,d2,d6,e9,j8,n3,plusaug23,r,r9,score61,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk0 17 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f23 frk22 13 ⟨F,L,N,U,rowX63,a1,a3,a4,b1,b4,b8,b9,bad62,c,c1,d2,d6,e1,e9,j8,r7,s3,score61,trivial⟩
        ·exact FQ.f25 frk26 4 ⟨B,C,F,L,N,U,rowX63,a3,a4,b0,b1,b4,b9,bad62,c,c1,c8,d6,e0,e9,j8,m4,n,q4,score61,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 18 ⟨c,plusaug89,trivial⟩
       ·rcases d6 with d6|d6
        ·exact FQ.f24 frk24 4 ⟨F,N,U,rowX63,a1,a3,a4,b1,b2,b7,b9,bad62,c,c0,c1,d6,d7,e1,j8,plusaug89,q,q4,r,s3,score61,trivial⟩
        ·exact FQ.f20 frk17 6 ⟨F,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,c1,d6,d7,e1,plusaug89,q,q4,s3,score61,trivial⟩
       ·exact FQ.f21 frk18 13 ⟨B,C,F,M,N,a4,b4,b8,bad62,c,c1,c8,d7,j,p,plusaug23,plusaug89,q,q4,r7,score62,x,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 19 ⟨c,plusaug89,trivial⟩
    ·rcases l9 with l9|l9
     ·rcases d6 with d6|d6
      ·rcases plusaug31 with plusaug31|plusaug31
       ·exact FQ.f22 frk20 14 ⟨F,M,N,Q,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d6,e9,j8,plusaug31,q,q4,r9,s3,score61,trivial⟩
       ·exact FQ.f24 frk24 5 ⟨N,Q,U,a1,a3,b1,b2,b4,b7,b9,bad62,c,c0,d6,e2,j8,n3,n9,plusaug23,plusaug31,plusaug89,r,r9,s3,trivial⟩
      ·rcases I with I|I|I
       ·exact FQ.f22 frk20 15 ⟨I,M,N,Q,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,d6,e2,e9,j8,l9,plusaug89,r9,s3,trivial⟩
       ·exact FQ.f7 frk7 0 ⟨I,U,a1,c,d6,plusaug20,plusaug89,s3,trivial⟩
       ·exact FQ.f22 frk20 16 ⟨F,I,M,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,d6,d7,e2,j8,l9,q,q4,r9,s3,score61,trivial⟩
     ·exact FQ.f22 frk20 17 ⟨B,C,F,M,N,Q,a1,a3,a4,b1,b4,b8,b9,bad62,c,c8,e9,j,l9,q,q4,r9,score61,trivial⟩
    ·exact FQ.f22 frk20 18 ⟨B,C,N,a4,b0,b1,b4,b9,bad62,c,c8,d2,e0,e9,j8,m4,n,p,plusaug23,q4,r9,score61,score62,trivial⟩
  ·rcases r7 with r7|r7
   ·rcases d6 with d6|d6
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 20 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f24 frk24 6 ⟨F,N,Q,U,a1,a4,b1,b4,b7,b9,bad62,c,d2,d6,j8,n,n3,p,plusaug23,plusaug89,q4,r7,s3,w,x,trivial⟩
     ·exact FQ.f24 frk24 7 ⟨B,C,F,L,M,N,Q,a4,b0,b4,b7,bad62,c,c8,d2,d6,e0,j8,m4,n,n3,p,q4,score61,x,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 21 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f23 frk22 14 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,d2,d6,j8,n,p,plusaug23,plusaug31,q4,r7,s3,w,x,trivial⟩
      ·rcases plusrootb157 with plusrootb157|plusrootb157
       ·exact FQ.f19 frk16 4 ⟨F,N,a4,b0,b1,b4,b9,bad62,c,d2,j8,n,p,plusaug23,plusaug31,plusrootb157,q4,r7,w,x,trivial⟩
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·exact FQ.f24 frk24 8 ⟨B,C,L,M,N,U,rowX63,a4,b1,b4,b7,b9,bad62,c,c8,d6,n,n3,p,plusaug23,pluscut3,pluspolar62,plusrootb157,score61,x,trivial⟩
        ·exact FQ.f23 frk22 15 ⟨B,C,F,L,M,N,U,rowX63,a4,a9,b1,b4,b9,bad62,c,c8,d6,e2,n,p,pluspolar62.1,plusrootb157,score61,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 22 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f20 frk17 7 ⟨F,Q,U,rowX63,a1,a4,bad62,c,d2,d6,j,j8,n,plusaug23,plusaug31,plusaug89,q4,s3,w,trivial⟩
      ·exact FQ.f23 frk22 16 ⟨F,L,N,U,rowX63,a4,b4,b7,bad62,c,d2,d6,e0,j8,m4,n,n3,p,plusaug23,plusaug31,plusaug89,q4,s3,w,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 23 ⟨c,plusaug89,trivial⟩
    ·rcases d6 with d6|d6
     ·exact FQ.f22 frk20 19 ⟨F,M,N,Q,U,a1,a4,b1,b7,b9,bad62,c,d2,d6,j8,n,n3,plusaug23,plusaug89,q4,s3,w,x,trivial⟩
     ·exact FQ.f21 frk18 14 ⟨F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,j8,n,plusaug23,plusaug89,q4,s3,w,x,trivial⟩
    ·exact FQ.f20 frk17 8 ⟨B,C,F,M,N,a4,b4,bad62,c,c8,d2,e2,e9,j8,n,p,pluscut3,r7,score61,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part27 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n9 with n9|n9
 ·exact tree67NrFlat_part26 M j4 U d0 a4 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f1 frk0 24 ⟨c,plusaug89,trivial⟩
  ·rcases d6 with d6|d6
   ·exact FQ.f20 frk17 9 ⟨F,K,M,N,Q,U,a1,a3,bad62,c,d4,d6,e2,j4,n9,old62,r,s3,trivial⟩
   ·exact FQ.f18 frk15 0 ⟨F,M,N,Q,U,a1,a3,b8,bad62,c,d6,e2,j,j4,n9,old62,s3,trivial⟩
  ·exact FQ.f22 frk20 20 ⟨B,C,F,M,N,a9,b1,b4,b8,b9,bad62,c,c8,e0,e2,j8,m4,n,n9,p,plusaug23,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part28 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases A with A|A
 ·exact FQ.f1 frk0 25 ⟨A,j8,trivial⟩
 ·exact tree67NrFlat_part27 M j4 U d0 a4 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part29 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases C with C|C
 ·exact tree67NrFlat_part25 M j4 U d0 a4 j d1 N a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 b7 B J r C q K c0 F d7 d2 e0 e1 j8 e9 q2 r9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 pluscross67 pluscut3 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part28 M j4 U d0 a4 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part30 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluscut3 with pluscut3|pluscut3
 ·exact tree67NrFlat_part29 M j4 U d0 a4 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·rcases q2 with q2|q2
  ·rcases A with A|A
   ·exact FQ.f1 frk0 26 ⟨A,j8,trivial⟩
   ·rcases C with C|C
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 27 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f24 frk24 9 ⟨B,C,J,M,N,Q,rowX63,a1,a4,b1,b7,b8,b9,bad62,c,c0,d4,e2,p,plusaug23,plusaug89,pluscut3,q2,r,trivial⟩
     ·rcases plusrootb157 with plusrootb157|plusrootb157
      ·exact FQ.f4 frk5 0 ⟨c,plusaug89,pluscut3,plusrootb157,trivial⟩
      ·rcases d6 with d6|d6
       ·exact FQ.f25 frk26 5 ⟨B,C,F,J,L,N,Q,rowX63,a4,b0,b1,b7,b9,bad62,c,c0,d6,e0,j8,m4,p,plusaug23,plusrootb157,r,trivial⟩
       ·rcases r7 with r7|r7
        ·rcases pluspolar62 with pluspolar62|pluspolar62
         ·rcases I with I|I|I
          ·rcases pluscross67 with pluscross67|pluscross67
           ·exact FQ.f25 frk26 6 ⟨B,C,I,J,K,L,N,U,a4,bad62,c,d2,d6,e0,e2,e9,j8,m4,p,pluscross67,pluspolar62,plusrootb157,r,r7,score62,trivial⟩
           ·rcases l9 with l9|l9
            ·exact FQ.f24 frk24 10 ⟨B,C,F,I,J,K,L,U,a4,b0,bad62,c,d6,e0,e2,j8,l9,m4,p,pluspolar62,plusrootb157,r,x,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·exact FQ.f24 frk24 11 ⟨B,C,I,J,K,L,N,a4,bad62,c,d0,d6,e0,e2,l9,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r,r7,trivial⟩
             ·exact FQ.f25 frk26 7 ⟨B,C,F,I,J,L,N,U,rowX63,a3,a4,b7,bad62,c,c0,d6,e0,j,j8,l9,m4,plusadv12,plusrootb157,r,r7,trivial⟩
             ·exact FQ.f24 frk24 12 ⟨B,C,I,J,K,L,N,a4,bad62,c,d0,d6,e0,e2,l9,m4,n,p,plusadv12,pluscross67,pluspolar62,q,r,r7,trivial⟩
             ·exact FQ.f24 frk24 13 ⟨B,C,I,J,K,Q,U,a4,bad62,c,d2,e0,e2,e9,l9,m4,p,plusadv12,pluscross67,pluspolar62,r,r7,x,trivial⟩
          ·exact FQ.f25 frk26 8 ⟨B,C,F,I,J,L,N,U,rowX63,a4,b0,b7,bad62,c,c0,d6,e0,e2,j,j8,m4,p,plusaug23,plusrootb157,r,trivial⟩
          ·exact FQ.f23 frk22 17 ⟨B,C,F,I,J,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,m4,plusaug23,pluspolar62,r7,score61,x,trivial⟩
         ·rcases pluscross67 with pluscross67|pluscross67
          ·exact FQ.f23 frk22 18 ⟨B,C,F,J,L,U,a0,a4,b4,bad62,c,d6,e0,e2,j,m4,p,pluscross67,pluscut3,pluspolar62.1,r7,score61,trivial⟩
          ·exact FQ.f23 frk22 19 ⟨B,C,F,J,L,N,U,a4,b4,bad62,c,d6,e0,e2,j,m4,p,pluscross67,pluscut3,pluspolar62.1,r7,score61,trivial⟩
        ·rcases plusrootb158 with plusrootb158|plusrootb158
         ·rcases pluscross67 with pluscross67|pluscross67
          ·exact FQ.f19 frk16 5 ⟨B,C,F,J,M,a4,bad62,c,e2,j,j8,p,plusaug23,pluscross67,pluscut3,plusrootb158,r7,score62,trivial⟩
          ·exact FQ.f19 frk16 6 ⟨B,C,J,M,N,a4,b4,bad62,c,e2,j,j8,p,plusaug23,pluscross67,plusrootb158,r7,score62,x,trivial⟩
         ·rcases pluscross67 with pluscross67|pluscross67
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·rcases I with I|I|I
            ·exact FQ.f24 frk24 14 ⟨B,C,I,J,K,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,j,j8,m4,p,pluscross67,pluspolar62,r,score62,trivial⟩
            ·exact FQ.f24 frk24 15 ⟨A,B,C,I,J,L,M,U,a0,a4,b7,bad62,c,c0,d6,e2,j,j8,p,plusaug23,pluscross67,plusrootb158,r,r7,trivial⟩
            ·exact FQ.f24 frk24 16 ⟨B,C,I,J,K,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,j,j8,m4,plusaug23,pluscross67,pluspolar62,r,score62,trivial⟩
           ·exact FQ.f22 frk20 21 ⟨B,C,F,J,L,M,U,a4,b4,bad62,c,d6,e2,j,n,p,pluscross67,pluscut3,pluspolar62.1,q,r7,score61,trivial⟩
          ·rcases I with I|I|I
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·exact FQ.f23 frk22 20 ⟨B,C,I,J,K,L,M,N,a4,b0,bad62,c,d0,d6,e2,j8,p,plusadv12,pluspolar62,plusrootb158,r,r7,x,trivial⟩
             ·exact FQ.f24 frk24 17 ⟨A,B,C,I,J,L,M,U,a0,a4,b7,bad62,c,c0,d6,e2,j,j8,p,plusadv12,plusrootb158,r,r7,x,trivial⟩
             ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
              ·exact FQ.f25 frk26 9 ⟨B,C,I,J,K,L,M,N,a4,bad62,c,d2,d6,e0,e2,e9,j,j8,m4,plusadv12,plusaug42,pluspolar62,r,x,trivial⟩
              ·exact FQ.f24 frk24 18 ⟨B,C,I,J,K,L,M,N,a4,bad62,c,d6,e0,e2,j,m4,n,p,plusadv12,plusaug42,pluscross67,pluspolar62,q,r,r7,trivial⟩
              ·exact FQ.f25 frk26 10 ⟨B,C,I,J,K,L,M,N,a4,bad62,c,d2,d6,e0,e9,j,j8,m4,p,plusadv12,plusaug42,pluspolar62,r,x,trivial⟩
             ·rcases plusrootb160 with plusrootb160|plusrootb160
              ·exact FQ.f24 frk24 19 ⟨A,B,C,I,J,K,M,U,a4,bad62,c,d2,e0,e2,e9,j8,m4,p,plusadv12,pluscross67,pluspolar62,plusrootb160,r,x,trivial⟩
              ·exact FQ.f23 frk22 21 ⟨B,C,I,J,K,M,U,a0,a4,b0,bad62,c,d1,e0,e2,m4,n,p,plusadv12,pluspolar62,plusrootb160,q,r,x,trivial⟩
            ·exact FQ.f22 frk20 22 ⟨B,C,I,J,L,M,U,a4,b4,bad62,c,d6,e2,j,n,p,pluscross67,pluscut3,pluspolar62.1,q,q2,r7,trivial⟩
           ·exact FQ.f24 frk24 20 ⟨B,C,F,I,J,L,U,a0,a4,b0,b7,bad62,c,c0,d6,j,j8,p,plusaug23,plusaug89,plusrootb158,r,r7,x,trivial⟩
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·exact FQ.f24 frk24 21 ⟨B,C,I,J,K,L,M,N,U,a4,b0,bad62,c,d6,e0,e2,j,m4,plusaug23,pluspolar62,r,score61,score62,x,trivial⟩
            ·exact FQ.f22 frk20 23 ⟨B,C,F,I,J,L,M,N,U,a4,b4,bad62,c,d6,e2,j,pluscross67,pluscut3,pluspolar62.1,r7,score61,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 28 ⟨c,plusaug89,trivial⟩
     ·rcases pluscross67 with pluscross67|pluscross67
      ·rcases plusaug31 with plusaug31|plusaug31
       ·exact FQ.f19 frk16 7 ⟨F,M,N,Q,a1,a3,a4,b1,b8,b9,bad62,c,e2,n,plusaug23,plusaug31,pluscross67,pluscut3,q,q2,trivial⟩
       ·rcases d6 with d6|d6
        ·exact FQ.f24 frk24 22 ⟨N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,c0,d6,e2,plusaug23,plusaug31,plusaug89,pluscross67,pluscut3,q2,r,s3,trivial⟩
        ·exact FQ.f7 frk7 1 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
      ·rcases plusaug31 with plusaug31|plusaug31
       ·exact FQ.f19 frk16 8 ⟨F,M,N,Q,a1,a3,a4,b1,b8,b9,bad62,c,e2,n,plusaug23,plusaug31,pluscross67,pluscut3,q,q2,trivial⟩
       ·rcases d6 with d6|d6
        ·exact FQ.f24 frk24 23 ⟨N,Q,U,a1,a3,a4,b1,b2,b7,b8,b9,bad62,c,c0,d6,e2,plusaug23,plusaug31,plusaug89,pluscross67,pluscut3,q2,r,s3,trivial⟩
        ·exact FQ.f7 frk7 2 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
     ·exact FQ.f21 frk18 15 ⟨B,C,F,M,N,rowX63,a4,b7,bad62,c,c0,c8,e0,e2,j,j8,m4,n,p,plusaug23,pluscut3,score61,trivial⟩
  ·rcases c with c|c|c
   ·exact FQ.f1 frk0 29 ⟨c,plusaug89,trivial⟩
   ·rcases d6 with d6|d6
    ·rcases l9 with l9|l9
     ·rcases e1 with e1|e1
      ·exact FQ.f19 frk16 9 ⟨F,Q,rowX63,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,l9,plusaug20,plusaug89,score61,trivial⟩
      ·rcases plusaug31 with plusaug31|plusaug31
       ·exact FQ.f21 frk18 16 ⟨F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x,trivial⟩
       ·rcases n3 with n3|n3
        ·exact FQ.f22 frk20 24 ⟨F,N,Q,U,rowX63,a1,a3,b1,b2,b7,b9,bad62,c,d6,e1,j8,n3,old62,plusaug31,plusaug89,s3,score61,trivial⟩
        ·rcases pluscross67 with pluscross67|pluscross67
         ·rcases plusaug18 with plusaug18|plusaug18
          ·exact FQ.f20 frk17 10 ⟨N,Q,U,a1,a3,a4,b7,bad62,c,d6,e1,j8,n3,plusaug18,plusaug23,plusaug31,plusaug89,pluscross67,s3,score61,trivial⟩
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk0 30 ⟨plusaug23,plusone62,trivial⟩
           ·exact FQ.f22 frk20 25 ⟨M,N,Q,U,a1,a3,b2,b7,bad62,c,c0,d6,e1,e2,j8,n3,plusaug31,plusaug89,pluscross67,plusone62,r,s3,trivial⟩
           ·exact FQ.f22 frk20 26 ⟨F,N,Q,U,a1,a3,b2,b7,bad62,c,c0,d6,e1,j8,n3,plusaug18,plusaug23,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
           ·exact FQ.f6 frk6 0 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
           ·exact FQ.f23 frk22 22 ⟨F,N,Q,U,a1,b2,b7,bad62,c,c0,d2,d6,e1,e9,j8,n3,plusaug18,plusaug23,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
           ·exact FQ.f3 frk4 2 ⟨Q,d4,plusaug20,plusone62,trivial⟩
           ·exact FQ.f3 frk4 3 ⟨a1,c,plusaug89,plusone62,trivial⟩
         ·exact FQ.f23 frk22 23 ⟨M,N,Q,U,a1,a3,b2,b7,bad62,c,c0,d6,e1,e2,j8,n3,plusaug23,plusaug31,plusaug89,pluscross67,q2,r,s3,trivial⟩
     ·exact FQ.f19 frk16 10 ⟨F,M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,e9,j,l9,old62,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases I with I|I|I
      ·exact FQ.f21 frk18 17 ⟨F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x,trivial⟩
      ·exact FQ.f21 frk18 18 ⟨F,I,M,N,U,rowX63,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,trivial⟩
      ·exact FQ.f21 frk18 19 ⟨F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x,trivial⟩
     ·exact FQ.f7 frk7 3 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
   ·rcases plusrootb158 with plusrootb158|plusrootb158
    ·exact FQ.f19 frk16 11 ⟨F,rowX63,a3,a4,a9,bad62,c,d2,e2,e9,j,j8,p,plusaug20,pluscut3,plusrootb158,q2,score61,trivial⟩
    ·rcases C with C|C
     ·rcases d6 with d6|d6
      ·exact FQ.f20 frk17 11 ⟨F,K,L,N,Q,rowX63,a4,bad62,c,d6,j,j8,p,plusaug20,plusaug23,plusrootb158,q2,r,w,trivial⟩
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·exact FQ.f22 frk20 27 ⟨B,C,F,J,L,U,a4,bad62,c,d6,e2,j,j8,p,plusaug20,plusaug23,pluspolar62,q2,score61,x,trivial⟩
       ·rcases pluscross67 with pluscross67|pluscross67
        ·exact FQ.f22 frk20 28 ⟨B,C,F,J,L,M,U,a0,a4,b4,bad62,c,d6,j,n,p,pluscross67,pluscut3,pluspolar62.1,q,q2,score61,trivial⟩
        ·exact FQ.f22 frk20 29 ⟨B,C,F,J,L,M,U,a0,a4,b4,bad62,c,d6,j,n,p,pluscross67,pluscut3,pluspolar62.1,q,q2,score61,trivial⟩
     ·exact FQ.f20 frk17 12 ⟨B,C,M,N,rowX63,a4,bad62,c,c8,e0,e2,j,m4,n,p,plusaug23,pluscut3,plusrootb158,score61,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part31 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89
 ·exact FQ.f20 frk17 13 ⟨F,M,Q,a0,a3,a4,b1,b2,b7,b8,b9,bad62,c0,d4,j,j8,old62,plusaug89,r,trivial⟩
 ·exact tree67NrFlat_part30 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part32 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases j8 with j8|j8
 ·exact tree67NrFlat_part23 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 bad62
 ·exact tree67NrFlat_part31 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part33 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases m4 with m4|m4
 ·exact tree67NrFlat_part16 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·exact tree67NrFlat_part32 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c1 I c b4 A b7 b2 B J c8 r n3 C q K c0 F d7 d2 e0 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 pluscross67 pluscut3 plusone62 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part34 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-uu)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases r7 with r7|r7
 ·rcases plusaug89 with plusaug89|plusaug89
  ·exact FQ.f20 frk17 14 ⟨C,F,J,M,Q,a3,a4,a9,b2,b7,bad62,j,j4,n3,plusaug89,plusrootb157,score62,w,trivial⟩
  ·rcases d6 with d6|d6
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases plusaug18 with plusaug18|plusaug18
     ·rcases r9 with r9|r9
      ·rcases m4 with m4|m4
       ·rcases l9 with l9|l9
        ·rcases c with c|c|c
         ·exact FQ.f1 frk0 31 ⟨c,plusaug89,trivial⟩
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk0 32 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f23 frk22 24 ⟨A,N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,m4,p,plusaug18,plusaug89,plusone62,pluspolar62,r,s3,x,trivial⟩
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·exact FQ.f1 frk0 33 ⟨plusone62,plusparA2,trivial⟩
           ·exact FQ.f26 frk27 0 ⟨B,C,J,N,Q,U,a1,a3,a4,b1,b9,bad62,c,c9,d6,m4,p,plusaug18,plusaug23,plusparA2,pluspolar62,r,r9,s3,x,trivial⟩
           ·exact FQ.f24 frk24 24 ⟨A,F,Q,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d6,m4,p,plusaug18,plusaug23,plusone62,plusparA2,pluspolar62,r,s3,trivial⟩
          ·exact FQ.f21 frk18 20 ⟨B,C,J,Q,rowX63,a1,b7,b8,bad62,c,j,n3,plusaug18,plusaug20,plusaug23,plusaug89,plusone62,pluspolar62,plusrootb157,score62,trivial⟩
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·exact FQ.f24 frk24 25 ⟨A,B,C,F,J,a1,b7,b8,bad62,c,c9,l9,m4,n3,plusaug18,plusaug23,plusaug89,plusone62,plusparA2,pluspolar62,plusrootb157,r,r9,x,trivial⟩
           ·exact FQ.f24 frk24 26 ⟨A,F,N,Q,U,a1,a4,b1,b9,bad62,c,c9,d6,m4,p,plusaug18,plusaug23,plusone62,plusparA2,pluspolar62,r,r9,s3,x,trivial⟩
           ·exact FQ.f25 frk26 11 ⟨A,F,Q,U,a1,a4,b2,b7,b8,bad62,c,c9,d6,m4,n3,p,plusaug18,plusaug89,plusone62,plusparA2,pluspolar62,r,r9,s3,x,trivial⟩
          ·exact FQ.f3 frk4 4 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk4 5 ⟨a1,c,plusaug89,plusone62,trivial⟩
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk0 34 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f19 frk16 12 ⟨A,Q,rowX63,a3,a4,b0,bad62,c,d2,e9,j,l9,p,plusaug18,plusaug89,plusone62,pluspolar62,plusrootb157,trivial⟩
          ·exact FQ.f22 frk20 30 ⟨A,N,U,a3,a4,b0,bad62,c,c9,d6,m4,p,plusaug18,plusaug20,plusaug23,plusone62,pluspolar62,plusrootb157,r,s3,x,trivial⟩
          ·exact FQ.f10 frk9 0 ⟨U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
          ·exact FQ.f22 frk20 31 ⟨A,F,N,U,a4,b0,bad62,c,c9,d6,m4,p,plusaug18,plusaug23,plusaug89,plusone62,pluspolar62,plusrootb157,r,r9,s3,x,trivial⟩
          ·exact FQ.f3 frk4 6 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f4 frk5 1 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f1 frk0 35 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f21 frk18 21 ⟨A,F,L,N,U,rowX63,a1,a3,a4,b4,b8,bad62,c,d6,j,l9,plusaug18,pluspolar62,r7,score61,x,trivial⟩
         ·exact FQ.f19 frk16 13 ⟨A,F,L,N,a3,a4,b0,bad62,c,d6,j,l9,plusaug18,pluspolar62,r7,r9,score61,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 0 ⟨c,plusaug89,trivial⟩
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·exact FQ.f16 frk14 2 ⟨A,L,U,a1,b1,b9,c,d6,p,plusaug18,plusaug41,plusaug89,pluspolar62,r7,r9,s3,x,trivial⟩
         ·rcases n9 with n9|n9
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk1 1 ⟨plusaug23,plusone62,trivial⟩
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·exact FQ.f24 frk24 27 ⟨B,C,J,N,a1,b3,b7,b8,bad62,c,d2,e0,e9,m4,n3,n9,plusaug18,plusaug41,plusaug89,plusone62,plusparA2,pluspolar62,r9,x,trivial⟩
            ·exact FQ.f7 frk7 4 ⟨b1,b9,plusaug18,plusaug20,plusaug41,plusparA2,r9,x,trivial⟩
            ·exact FQ.f22 frk20 32 ⟨A,Q,U,a1,a3,a4,b1,b9,bad62,c,d2,d6,e9,plusaug18,plusaug41,plusaug89,plusone62,plusparA2,pluspolar62,r9,s3,x,trivial⟩
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·exact FQ.f1 frk1 2 ⟨plusone62,plusparA2,trivial⟩
            ·exact FQ.f7 frk7 5 ⟨b1,b9,plusaug18,plusaug20,plusaug41,plusparA2,r9,x,trivial⟩
            ·exact FQ.f23 frk22 25 ⟨Q,U,a1,a3,a4,b1,b2,b3,b7,b9,bad62,c,d6,n3,plusaug18,plusaug23,plusaug41,plusone62,plusparA2,r9,s3,score61,x,trivial⟩
           ·exact FQ.f23 frk22 26 ⟨B,C,F,J,Q,a1,b3,b7,b8,bad62,c,e0,j,m4,n3,plusaug18,plusaug41,plusaug89,plusone62,pluspolar62,r9,score62,x,trivial⟩
           ·exact FQ.f21 frk18 22 ⟨A,F,N,U,a1,a3,a4,b1,b9,bad62,c,d6,plusaug18,plusaug41,plusaug89,plusone62,pluspolar62,r9,s3,score61,x,trivial⟩
           ·exact FQ.f3 frk4 7 ⟨Q,d4,plusaug20,plusone62,trivial⟩
           ·exact FQ.f3 frk4 8 ⟨a1,c,plusaug89,plusone62,trivial⟩
          ·exact FQ.f23 frk22 27 ⟨B,C,F,J,N,Q,U,rowX63,a1,a3,b1,b3,b9,bad62,c,d4,d6,j4,n9,plusaug18,s3,score62,x,trivial⟩
         ·exact FQ.f2 frk3 0 ⟨plusaug18,plusaug41,trivial⟩
        ·exact FQ.f21 frk18 23 ⟨A,B,C,J,N,a3,a4,bad62,c,e0,m4,p,plusaug18,plusaug23,plusaug89,pluspolar62,plusrootb157,r9,score61,score62,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 3 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk24 28 ⟨B,C,J,N,Q,U,a1,a4,b0,b1,b3,b9,bad62,c,d6,p,plusaug18,plusaug23,plusaug89,pluspolar62,r7,r9,s3,score62,trivial⟩
       ·exact FQ.f21 frk18 24 ⟨B,C,J,N,U,a3,a4,b0,b4,b8,bad62,c,j,p,plusaug18,plusaug23,pluspolar62,plusrootb157,r9,score62,trivial⟩
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·exact FQ.f12 frk11 0 ⟨L,U,b0,b1,b4,b9,d6,e1,p,plusaug18,plusaug42,plusrootb157,r7,trivial⟩
      ·exact FQ.f13 frk12 0 ⟨A,U,b1,b9,d6,e1,p,plusaug18,plusaug20,plusaug42,pluspolar62,plusrootb157,r7,s3,trivial⟩
      ·exact FQ.f2 frk3 1 ⟨plusaug18,plusaug42,trivial⟩
    ·rcases m4 with m4|m4
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 4 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk24 29 ⟨F,L,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug23,plusaug31,plusrootb157,r,r7,w,x,trivial⟩
       ·exact FQ.f23 frk22 28 ⟨F,L,M,N,U,a4,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug31,plusrootb157,r,r7,score61,w,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 5 ⟨c,plusaug89,trivial⟩
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·exact FQ.f1 frk1 6 ⟨plusaug23,plusone62,trivial⟩
        ·exact FQ.f23 frk22 29 ⟨N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
        ·exact FQ.f26 frk27 1 ⟨A,C,F,J,N,U,a1,a3,b0,b2,b7,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusone62,pluspolar62.1,r,s3,x,trivial⟩
        ·exact FQ.f6 frk6 1 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
        ·exact FQ.f25 frk26 12 ⟨A,F,N,U,a1,a3,a4,b0,b2,b7,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusaug89,plusone62,pluspolar62.1,r,s3,w,trivial⟩
        ·exact FQ.f3 frk4 9 ⟨Q,d4,plusaug20,plusone62,trivial⟩
        ·exact FQ.f3 frk4 10 ⟨a1,c,plusaug89,plusone62,trivial⟩
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·exact FQ.f1 frk1 7 ⟨plusaug23,plusone62,trivial⟩
        ·exact FQ.f21 frk18 25 ⟨rowX63,a3,a4,b0,b8,bad62,c,c9,d2,e1,e9,j,m4,p,plusaug31,plusaug89,plusone62,plusrootb157,r,trivial⟩
        ·exact FQ.f24 frk24 30 ⟨A,F,N,U,a3,b0,b2,b4,b7,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusone62,pluspolar62.1,plusrootb157,r,s3,x,trivial⟩
        ·exact FQ.f10 frk9 1 ⟨U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
        ·exact FQ.f22 frk20 33 ⟨A,F,N,U,a3,a4,b0,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,plusaug89,plusone62,pluspolar62.1,plusrootb157,r,s3,x,trivial⟩
        ·exact FQ.f3 frk4 11 ⟨Q,d4,plusaug20,plusone62,trivial⟩
        ·exact FQ.f4 frk5 2 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
     ·rcases q2 with q2|q2
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 8 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f25 frk26 13 ⟨A,B,C,F,J,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,q2,r7,s3,score62,w,x,trivial⟩
        ·exact FQ.f22 frk20 34 ⟨F,L,N,U,a3,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,plusrootb157,r7,score62,w,x,trivial⟩
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases c with c|c|c
         ·exact FQ.f1 frk1 9 ⟨c,plusaug89,trivial⟩
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·exact FQ.f23 frk22 30 ⟨A,B,C,F,J,N,Q,rowX63,a1,b7,b8,bad62,c,e0,m4,n3,plusaug18,plusaug31,plusaug89,plusparA2,pluspolar62.2,q2,score62,trivial⟩
          ·exact FQ.f25 frk26 14 ⟨C,F,J,N,U,a1,a3,b0,b1,b2,b7,b9,bad62,c,d6,n3,p,plusaug18,plusaug31,plusparA2,pluspolar62.1,r7,s3,score62,x,trivial⟩
          ·exact FQ.f25 frk26 15 ⟨A,C,F,J,U,a1,a3,b2,b7,bad62,c,d6,e0,m4,n3,p,plusaug18,plusaug31,plusaug89,plusparA2,pluspolar62.1,q2,s3,score62,x,trivial⟩
         ·exact FQ.f23 frk22 31 ⟨A,N,U,a3,a4,b0,b2,b7,bad62,c,d6,e0,m4,n3,p,plusaug18,plusaug23,plusaug31,plusaug89,pluspolar62.1,s3,score62,x,trivial⟩
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·exact FQ.f11 frk10 0 ⟨L,U,b0,b1,b9,d6,e1,p,plusaug18,plusaug31,plusaug42,r7,trivial⟩
         ·exact FQ.f2 frk3 2 ⟨A,plusaug42,q2,trivial⟩
         ·exact FQ.f2 frk3 3 ⟨plusaug18,plusaug42,trivial⟩
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·exact FQ.f11 frk10 1 ⟨L,U,a9,d4,d6,p,plusaug41,pluspolar62.1,q2,r7,s3,trivial⟩
       ·exact FQ.f2 frk3 4 ⟨b3,plusaug41,q2,trivial⟩
       ·exact FQ.f12 frk11 1 ⟨Q,U,b3,d6,e1,plusaug20,plusaug41,pluspolar62.1,plusrootb157,q2,r7,s3,trivial⟩
   ·rcases m4 with m4|m4
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 10 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f23 frk22 32 ⟨F,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,m4,p,plusaug23,plusaug31,plusrootb157,r,r7,w,x,trivial⟩
      ·exact FQ.f23 frk22 33 ⟨F,L,N,U,a4,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug23,plusaug31,plusrootb157,r,r7,score61,w,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 11 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f7 frk7 6 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
      ·exact FQ.f8 frk8 0 ⟨U,b0,c,d6,plusaug20,plusaug31,plusaug89,plusrootb157,s3,trivial⟩
    ·rcases q2 with q2|q2
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 12 ⟨c,plusaug89,trivial⟩
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·exact FQ.f24 frk24 31 ⟨A,B,C,F,J,N,Q,U,a1,b4,b7,b8,bad62,c,e0,m4,n3,plusaug89,plusparA2,pluspolar62,plusrootb157,q2,score62,x,trivial⟩
        ·exact FQ.f25 frk26 16 ⟨A,B,C,F,J,K,N,Q,U,a1,a4,b0,bad62,c,d2,d6,e9,p,plusparA2,pluspolar62,r,r7,s3,score62,x,trivial⟩
        ·exact FQ.f24 frk24 32 ⟨A,B,C,F,J,Q,U,a1,a4,b4,b8,bad62,c,d2,d6,e9,p,plusaug89,plusparA2,pluspolar62,r7,s3,score62,x,trivial⟩
       ·exact FQ.f23 frk22 34 ⟨A,B,C,F,J,N,Q,U,a4,b0,b4,bad62,c,d2,d6,e9,p,plusaug89,pluspolar62,plusrootb157,s3,score62,x,trivial⟩
      ·rcases plusaug31 with plusaug31|plusaug31
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 13 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f23 frk22 35 ⟨A,F,N,U,a1,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,pluspolar62.1,q2,r7,s3,score62,w,x,trivial⟩
        ·exact FQ.f22 frk20 35 ⟨F,L,N,U,a4,b1,b4,b9,bad62,c,d2,d6,e9,p,plusaug31,pluspolar62.2,plusrootb157,q2,r7,score61,w,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 14 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f25 frk26 17 ⟨A,B,C,F,J,N,Q,U,rowX63,a1,b7,bad62,c,d6,e0,e1,m4,n3,plusaug31,plusaug89,pluspolar62.1,plusrootb157,q2,s3,score62,trivial⟩
        ·exact FQ.f24 frk24 33 ⟨B,C,F,J,N,Q,U,b0,b3,b4,b7,bad62,c,d6,e0,m4,n3,plusaug31,plusaug89,pluspolar62.1,plusrootb157,s3,score62,x,trivial⟩
     ·exact FQ.f10 frk9 2 ⟨Q,U,a9,d6,plusaug20,plusrootb157,q2,r7,s3,trivial⟩
 ·rcases c with c|c|c
  ·exact FQ.f20 frk17 15 ⟨C,F,J,M,Q,a3,a4,a9,b2,b7,bad62,c,j,j4,n3,plusrootb157,score62,w,trivial⟩
  ·rcases plusaug89 with plusaug89|plusaug89
   ·exact FQ.f21 frk18 26 ⟨C,F,J,M,Q,a1,a3,a4,a9,b2,b7,bad62,c,j,j4,n3,plusaug89,score62,w,trivial⟩
   ·rcases n9 with n9|n9
    ·rcases d6 with d6|d6
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f24 frk24 34 ⟨B,C,F,J,M,N,Q,U,a1,a4,a9,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score62,w,x,trivial⟩
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·exact FQ.f25 frk26 18 ⟨C,F,J,N,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,e9,n3,n9,plusaug31,plusaug41,plusaug89,s3,score62,x,trivial⟩
       ·exact FQ.f26 frk27 2 ⟨B,C,F,J,M,N,U,rowX63,a1,b3,b7,bad62,c,c0,d2,d6,e9,n3,n9,plusaug31,plusaug41,r,r7,s3,score62,x,trivial⟩
       ·exact FQ.f25 frk26 19 ⟨C,F,J,M,N,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,e1,e9,n3,n9,plusaug31,plusaug41,s3,score62,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases I with I|I|I
       ·exact FQ.f24 frk24 35 ⟨B,C,F,I,J,M,N,Q,U,a1,a4,b1,b3,b8,b9,bad62,c,d2,d6,e9,p,plusaug31,s3,x,trivial⟩
       ·exact FQ.f20 frk17 16 ⟨F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e1,e9,plusaug31,s3,score61,trivial⟩
       ·exact FQ.f21 frk18 27 ⟨F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x,trivial⟩
      ·exact FQ.f7 frk7 7 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
    ·exact FQ.f22 frk21 0 ⟨B,C,F,J,N,Q,a1,b1,b3,b7,b8,b9,bad62,c,d4,e2,n3,n9,p,plusaug23,score62,x,trivial⟩
  ·exact FQ.f23 frk23 0 ⟨B,C,F,J,M,N,Q,U,a4,b3,b4,b7,b8,bad62,c,d2,e9,n3,p,plusrootb157,r7,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part35 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-uu)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·exact tree67NrFlat_part34 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B J r n3 C K c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f20 frk17 17 ⟨F,M,Q,a0,a3,a9,b2,b7,bad62,c,c0,d4,j,n3,p,plusrootb157,r,score62,w,trivial⟩
  ·exact FQ.f19 frk16 14 ⟨A,F,N,a1,a3,a4,a9,b8,bad62,c,d2,e9,j,p,plusaug20,plusrootb157,score61,w,x,trivial⟩
  ·rcases d6 with d6|d6
   ·rcases plusaug89 with plusaug89|plusaug89
    ·exact FQ.f21 frk18 28 ⟨F,M,Q,a0,a3,a4,a9,b0,b2,b7,bad62,c,c0,j,p,plusaug89,plusrootb157,r,score61,w,trivial⟩
    ·rcases r9 with r9|r9
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases l9 with l9|l9
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f22 frk21 1 ⟨B,C,F,J,K,L,Q,rowX63,a4,b0,b3,bad62,c,c1,d1,d6,e1,l9,p,pluspolar62,plusrootb157,r,trivial⟩
        ·rcases m4 with m4|m4
         ·rcases plusaug18 with plusaug18|plusaug18
          ·exact FQ.f21 frk18 29 ⟨A,L,rowX63,a3,a4,b0,bad62,c,c1,c9,d6,l9,m4,p,plusaug18,plusaug20,plusaug23,pluspolar62,plusrootb157,r,x,trivial⟩
          ·exact FQ.f24 frk25 0 ⟨C,F,J,L,Q,a4,b0,b2,b3,b7,bad62,c,c9,d6,e1,l9,m4,n3,p,plusaug18,plusaug20,plusrootb157,r,r9,trivial⟩
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·exact FQ.f24 frk25 1 ⟨A,F,K,L,U,rowX63,a4,b2,b7,bad62,c,c0,d6,e0,j4,l9,m4,p,plusaug42,pluspolar62,plusrootb157,r,r9,x,trivial⟩
          ·exact FQ.f20 frk17 18 ⟨A,F,K,L,Q,a3,a4,bad62,c,c1,d6,l9,p,plusaug20,plusaug42,pluspolar62,plusrootb157,r,score61,x,trivial⟩
          ·exact FQ.f22 frk21 2 ⟨A,B,C,F,J,K,N,a3,a4,bad62,c,e0,l9,m4,p,plusaug23,plusaug42,pluspolar62,plusrootb157,r,r9,x,trivial⟩
        ·exact FQ.f22 frk21 3 ⟨F,K,L,N,rowX63,a3,a4,b0,b2,b3,b7,bad62,c,c0,c1,d4,d6,e1,l9,plusaug23,plusrootb157,r,trivial⟩
       ·exact FQ.f22 frk21 4 ⟨A,B,C,F,J,K,L,N,a4,b0,bad62,c,d6,e2,j,l9,pluspolar62,plusrootb157,r,r9,score61,x,trivial⟩
      ·exact FQ.f24 frk25 2 ⟨A,B,C,J,L,Q,U,a0,b4,b7,bad62,c,d2,d6,e2,e9,j,n3,plusaug20,plusaug23,pluspolar62.1,plusrootb157,r9,x,trivial⟩
     ·rcases I with I|I|I
      ·exact FQ.f22 frk21 5 ⟨B,C,I,J,K,L,M,N,Q,a3,a4,b0,b3,bad62,c,d6,e1,j,p,plusrootb157,r,r9,trivial⟩
      ·exact FQ.f22 frk21 6 ⟨I,L,a3,a4,b0,b2,b3,b7,bad62,c,c0,d6,e1,j,n3,p,plusaug20,plusaug23,plusrootb157,r,r9,score62,trivial⟩
      ·exact FQ.f22 frk21 7 ⟨F,I,K,L,N,a3,a4,b0,b2,b3,b7,bad62,c,c0,d6,e1,j,plusaug23,plusaug89,plusrootb157,r,r9,trivial⟩
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases I with I|I|I
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·rcases r7 with r7|r7
        ·exact FQ.f21 frk18 30 ⟨A,I,K,L,U,rowX63,a0,a3,a4,b0,bad62,c,d6,e1,j,plusaug31,plusaug42,pluspolar62,plusrootb157,r,r7,trivial⟩
        ·rcases plusrootb158 with plusrootb158|plusrootb158
         ·exact FQ.f23 frk23 1 ⟨B,C,I,J,L,M,U,a4,b0,b3,bad62,c,d2,d6,e2,e9,j,p,pluspolar62,plusrootb158,r7,x,trivial⟩
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·exact FQ.f23 frk23 2 ⟨B,C,I,J,K,L,M,N,a4,b0,b3,bad62,c,d6,e2,p,plusadv12,plusaug42,pluspolar62,plusrootb158,r,r7,x,trivial⟩
          ·exact FQ.f21 frk18 31 ⟨F,I,K,L,U,a0,a3,a4,b0,bad62,c,d6,e2,j,plusadv12,plusaug31,plusrootb158,r,r7,x,trivial⟩
          ·exact FQ.f24 frk25 3 ⟨A,B,C,I,J,K,L,M,N,a4,b0,bad62,c,d2,d6,e2,e9,j,plusadv12,plusaug42,pluspolar62,plusrootb158,r,x,trivial⟩
          ·exact FQ.f23 frk23 3 ⟨A,B,C,I,J,K,U,a0,a4,b0,bad62,c,d1,d2,e2,e9,p,plusadv12,plusaug42,pluspolar62,plusrootb158,r,x,trivial⟩
       ·exact FQ.f24 frk25 4 ⟨A,B,C,F,I,J,K,L,U,a0,a4,bad62,c,d2,d6,e2,e9,j,p,plusaug31,plusaug42,pluspolar62,r,x,trivial⟩
       ·exact FQ.f23 frk23 4 ⟨A,B,C,I,J,K,L,M,U,a0,a4,b0,bad62,c,d6,j,p,plusaug31,plusaug42,pluspolar62,r,score62,x,trivial⟩
      ·exact FQ.f23 frk23 5 ⟨I,L,U,rowX63,a0,a3,a4,b0,b2,b3,b7,bad62,c,c0,d6,e1,j,n3,p,plusaug20,plusaug31,plusrootb157,r,trivial⟩
     ·rcases l9 with l9|l9
      ·rcases plusaug89 with plusaug89|plusaug89
       ·exact FQ.f21 frk18 32 ⟨F,M,Q,a0,a3,a4,a9,b0,b2,b7,bad62,c,c0,j,p,plusaug89,plusrootb157,r,score61,w,trivial⟩
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f23 frk23 6 ⟨I,L,U,rowX63,a0,a3,a4,b0,b2,b3,b7,bad62,c,c0,c1,d6,e1,l9,n3,p,plusaug20,plusrootb157,r,trivial⟩
        ·rcases m4 with m4|m4
         ·exact FQ.f24 frk25 5 ⟨A,F,I,L,U,a4,b0,b2,b7,bad62,c,c1,c9,d6,l9,m4,n3,p,plusaug20,plusaug23,pluspolar62,plusrootb157,r,w,trivial⟩
         ·exact FQ.f25 frk26 20 ⟨C,F,I,J,L,N,U,a3,b2,b3,b7,bad62,c,c0,d6,e0,m4,n3,p,plusaug20,plusaug23,plusaug89,plusrootb157,r,x,trivial⟩
        ·exact FQ.f21 frk18 33 ⟨F,I,K,L,U,rowX63,a3,a4,b0,bad62,c,c1,d1,d6,e2,l9,plusaug23,plusrootb157,r,trivial⟩
      ·exact FQ.f21 frk18 34 ⟨F,I,K,L,U,rowX63,a0,a3,a4,b0,bad62,c,d6,e2,j,l9,plusrootb157,r,score61,trivial⟩
     ·exact FQ.f22 frk21 8 ⟨A,B,C,F,I,J,L,M,U,a4,b0,bad62,c,d6,e2,j,plusaug23,pluspolar62,score61,x,trivial⟩
    ·rcases I with I|I|I
     ·rcases pluscut3 with pluscut3|pluscut3
      ·rcases r7 with r7|r7
       ·exact FQ.f21 frk18 35 ⟨A,I,L,U,a0,a3,a4,a9,b4,bad62,c,d2,d6,e9,j,p,pluspolar62.1,plusrootb157,r7,w,x,trivial⟩
       ·rcases r9 with r9|r9
        ·rcases plusaug18 with plusaug18|plusaug18
         ·exact FQ.f21 frk19 0 ⟨A,I,L,M,U,a0,a3,a4,a9,bad62,c,d2,d6,e9,j,p,plusaug18,pluspolar62.1,plusrootb157,r9,x,trivial⟩
         ·exact FQ.f21 frk19 1 ⟨A,F,I,L,U,a4,b4,bad62,c,d2,d6,e9,j,p,plusaug18,pluscut3,pluspolar62.1,plusrootb157,r7,r9,x,trivial⟩
        ·exact FQ.f23 frk23 7 ⟨A,B,C,I,J,L,M,U,a0,a4,b4,bad62,c,d2,d6,e9,j,p,pluspolar62.1,plusrootb157,r9,w,x,trivial⟩
      ·exact FQ.f23 frk23 8 ⟨A,B,C,I,J,L,M,U,a0,a4,b0,bad62,c,d2,d6,e2,e9,j,p,pluscut3,pluspolar62.1,x,trivial⟩
     ·exact FQ.f23 frk23 9 ⟨A,B,C,F,I,J,L,U,a0,b0,b7,bad62,c,d6,e2,j,n3,p,plusaug20,pluspolar62.1,plusrootb157,score62,x,trivial⟩
     ·exact FQ.f23 frk23 10 ⟨A,B,C,F,I,J,L,M,U,a0,a4,b4,bad62,c,d2,d6,e9,j,pluspolar62.1,plusrootb157,score61,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part36 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases d6 with d6|d6
 ·rcases q4 with q4|q4
  ·rcases m4 with m4|m4
   ·rcases r9 with r9|r9
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 15 ⟨c,plusaug89,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f23 frk23 11 ⟨A,F,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,m4,plusaug23,plusaug31,plusrootb157,r,r7,r9,x,trivial⟩
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·exact FQ.f1 frk1 16 ⟨plusaug23,plusone62,trivial⟩
       ·exact FQ.f23 frk23 12 ⟨N,Q,U,rowX63,a1,a3,a4,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,r9,s3,trivial⟩
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·exact FQ.f1 frk1 17 ⟨plusone62,plusparA2,trivial⟩
        ·exact FQ.f26 frk27 3 ⟨F,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug31,plusparA2,r,r9,s3,x,trivial⟩
        ·exact FQ.f24 frk25 6 ⟨F,Q,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d6,e1,m4,p,plusaug23,plusaug31,plusone62,plusparA2,r,s3,trivial⟩
       ·exact FQ.f6 frk6 2 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
       ·exact FQ.f26 frk27 4 ⟨F,N,U,rowX63,a1,a4,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusaug89,plusone62,r,r9,s3,x,trivial⟩
       ·exact FQ.f3 frk4 12 ⟨Q,d4,plusaug20,plusone62,trivial⟩
       ·exact FQ.f3 frk4 13 ⟨a1,c,plusaug89,plusone62,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f24 frk25 7 ⟨A,B,C,F,N,U,a4,a9,b1,b4,b8,b9,bad62,c,c9,e9,m4,plusaug31,plusrootb157,q4,r,r7,r9,score61,x,trivial⟩
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·exact FQ.f1 frk1 18 ⟨plusaug23,plusone62,trivial⟩
       ·exact FQ.f21 frk19 2 ⟨rowX63,a3,a4,b0,b8,bad62,c,c9,d2,e1,e9,j,m4,p,plusaug31,plusaug89,plusone62,plusrootb157,r,trivial⟩
       ·exact FQ.f22 frk21 9 ⟨N,U,rowX63,a3,a4,bad62,c,c9,d6,e1,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusrootb157,r,r9,s3,trivial⟩
       ·exact FQ.f10 frk9 3 ⟨U,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
       ·exact FQ.f22 frk21 10 ⟨A,F,N,U,rowX63,a4,a9,b0,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,plusaug89,plusone62,plusrootb157,r,s3,w,trivial⟩
       ·exact FQ.f3 frk4 14 ⟨Q,d4,plusaug20,plusone62,trivial⟩
       ·exact FQ.f4 frk5 3 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 19 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f27 frk28 0 ⟨A,B,C,N,Q,U,a1,a3,a4,b0,b1,b7,b9,bad62,c,c8,c9,d6,e1,e9,m4,n3,plusaug23,plusaug89,q4,r9,s3,score62,trivial⟩
     ·exact FQ.f22 frk21 11 ⟨A,B,C,N,Q,U,a3,a4,a9,b0,b4,bad62,c,c8,e1,e9,j,p,plusaug23,plusrootb157,q4,r9,score62,trivial⟩
   ·rcases n9 with n9|n9
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 20 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f25 frk26 21 ⟨A,B,C,F,N,Q,U,a1,a4,a9,b1,b4,b9,bad62,c,c8,d2,d6,e9,plusaug31,plusrootb157,q4,r7,s3,score61,x,trivial⟩
      ·exact FQ.f24 frk25 8 ⟨A,B,C,F,L,N,Q,U,a4,b1,b4,b9,bad62,c,c8,d2,d6,e9,p,plusaug31,plusrootb157,q4,score61,w,x,trivial⟩
     ·rcases q2 with q2|q2
      ·rcases r9 with r9|r9
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 21 ⟨c,plusaug89,trivial⟩
        ·rcases plusaug18 with plusaug18|plusaug18
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk1 22 ⟨plusaug23,plusone62,trivial⟩
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·exact FQ.f20 frk17 19 ⟨N,Q,rowX63,a1,a3,a4,a9,b2,b7,b8,bad62,c,d2,e1,e9,n3,plusaug89,plusone62,plusparA2,trivial⟩
           ·exact FQ.f8 frk8 1 ⟨A,b1,b9,plusaug18,plusaug20,plusparA2,q2,r9,x,trivial⟩
           ·exact FQ.f24 frk25 9 ⟨Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,d2,d6,e9,n3,plusaug18,plusaug31,plusaug89,plusone62,plusparA2,q2,r9,s3,x,trivial⟩
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·exact FQ.f1 frk1 23 ⟨plusone62,plusparA2,trivial⟩
           ·exact FQ.f8 frk8 2 ⟨A,b1,b9,plusaug18,plusaug20,plusparA2,q2,r9,x,trivial⟩
           ·exact FQ.f23 frk23 13 ⟨Q,U,a1,a3,a4,b1,b2,b7,b9,bad62,c,d6,n3,plusaug18,plusaug23,plusaug31,plusone62,plusparA2,q2,r9,s3,score61,x,trivial⟩
          ·exact FQ.f6 frk6 3 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
          ·exact FQ.f21 frk19 3 ⟨A,F,N,U,a1,a3,a4,b1,b9,bad62,c,d6,plusaug18,plusaug31,plusaug89,plusone62,q2,r9,s3,score61,x,trivial⟩
          ·exact FQ.f3 frk4 15 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk4 16 ⟨a1,c,plusaug89,plusone62,trivial⟩
         ·exact FQ.f25 frk26 22 ⟨C,F,N,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,c0,c8,d6,e1,e9,n3,n9,plusaug18,plusaug31,q2,q4,r9,s3,trivial⟩
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·exact FQ.f24 frk25 10 ⟨A,B,C,F,N,U,rowX63,b4,b7,b8,bad62,c,c8,e0,e9,m4,n3,n9,plusaug20,plusaug31,plusaug89,plusparA2,q2,q4,score62,trivial⟩
         ·exact FQ.f21 frk19 4 ⟨F,N,U,rowX63,a3,a4,b0,bad62,c,d2,d6,e1,e9,p,plusaug23,plusaug31,plusparA2,plusrootb157,s3,score61,trivial⟩
         ·exact FQ.f24 frk25 11 ⟨C,F,U,rowX63,a3,a4,b0,b2,b3,b4,b7,bad62,c,c8,e0,e1,e9,m4,n3,p,plusaug23,plusaug31,plusparA2,q4,score61,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 24 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f26 frk27 5 ⟨C,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c8,d6,e1,e9,n3,plusaug23,plusaug31,plusaug89,q4,r7,r9,s3,score62,trivial⟩
        ·exact FQ.f24 frk25 12 ⟨C,N,U,a3,a4,b0,b4,b7,bad62,c,c8,e0,e1,e9,m4,n3,p,plusaug20,plusaug23,plusaug31,plusrootb157,q4,r9,score62,trivial⟩
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·exact FQ.f11 frk10 2 ⟨L,U,a9,b1,b3,b9,d4,d6,p,plusaug41,q2,r7,trivial⟩
       ·exact FQ.f2 frk3 5 ⟨b3,plusaug41,q2,trivial⟩
       ·exact FQ.f13 frk12 1 ⟨U,b1,b3,b9,d6,e1,p,plusaug20,plusaug31,plusaug41,plusrootb157,q2,r7,s3,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 25 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f21 frk19 5 ⟨F,N,Q,U,rowX63,a1,a3,b0,b1,b9,bad62,c,d4,d6,e2,j4,n9,r7,s3,score62,x,trivial⟩
     ·exact FQ.f23 frk23 14 ⟨A,B,C,F,N,Q,U,rowX63,a3,b0,b4,bad62,c,c8,d4,e0,e9,j4,m4,n9,p,plusrootb157,q4,score62,trivial⟩
  ·rcases pluspolar62 with pluspolar62|pluspolar62
   ·rcases c with c|c|c
    ·exact FQ.f1 frk1 26 ⟨c,plusaug89,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·exact FQ.f23 frk23 15 ⟨A,F,N,U,a1,a3,a4,b1,b4,b9,bad62,c,d2,d6,e9,n,p,plusaug23,plusaug31,pluspolar62,q4,r7,s3,x,trivial⟩
     ·rcases r9 with r9|r9
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·exact FQ.f20 frk17 20 ⟨F,N,Q,a1,a3,a4,a9,b2,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,trivial⟩
       ·exact FQ.f25 frk26 23 ⟨F,N,Q,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,n,n3,p,plusaug31,plusparA2,q4,r7,r9,s3,score62,x,trivial⟩
       ·exact FQ.f25 frk26 24 ⟨F,Q,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,n,n3,plusaug31,plusaug89,plusparA2,q4,r7,r9,s3,score62,w,x,trivial⟩
      ·exact FQ.f24 frk25 13 ⟨F,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,d6,e1,n3,plusaug23,plusaug31,plusaug89,r7,r9,s3,score62,trivial⟩
    ·exact FQ.f22 frk21 12 ⟨B,C,F,N,U,a4,b0,b3,b4,b8,bad62,c,c8,d2,n,p,plusaug23,plusaug89,pluspolar62,plusrootb157,q4,score62,x,trivial⟩
   ·rcases m4 with m4|m4
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 27 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f24 frk25 14 ⟨F,L,N,Q,U,a1,a4,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug23,plusaug31,plusrootb157,r,r7,w,x,trivial⟩
      ·exact FQ.f23 frk23 16 ⟨F,L,M,N,U,a4,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug31,plusrootb157,r,r7,score61,w,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 28 ⟨c,plusaug89,trivial⟩
      ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
       ·exact FQ.f20 frk17 21 ⟨F,N,Q,a1,a3,a4,a9,b2,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,trivial⟩
       ·exact FQ.f25 frk26 25 ⟨A,F,N,Q,U,a1,a3,b0,b2,b7,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusparA2,pluspolar62.1,r,s3,x,trivial⟩
       ·exact FQ.f26 frk27 6 ⟨F,Q,U,a1,a3,b0,b2,b3,b7,bad62,c,c9,d2,d6,m4,n,n3,p,plusaug31,plusaug89,plusparA2,pluspolar62.1,q4,r,s3,score62,w,trivial⟩
      ·exact FQ.f23 frk23 17 ⟨F,N,U,a4,a9,b0,b2,b3,b7,b8,bad62,c,d2,d6,n,n3,p,plusaug23,plusaug31,plusaug89,plusrootb157,q4,s3,w,trivial⟩
    ·rcases r9 with r9|r9
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 29 ⟨c,plusaug89,trivial⟩
      ·rcases plusaug31 with plusaug31|plusaug31
       ·exact FQ.f22 frk21 13 ⟨A,F,N,Q,U,a1,a4,a9,b4,bad62,c,d2,d6,n,plusaug23,plusaug31,pluspolar62.1,plusrootb157,q4,r7,r9,s3,x,trivial⟩
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·exact FQ.f20 frk17 22 ⟨F,N,Q,a1,a3,a4,a9,b2,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,trivial⟩
        ·exact FQ.f24 frk25 15 ⟨A,F,N,Q,U,a1,a3,b2,b7,bad62,c,d2,d6,j4,n,n3,p,plusaug31,plusparA2,pluspolar62.1,q4,r7,r9,s3,x,trivial⟩
        ·exact FQ.f24 frk25 16 ⟨F,Q,U,a1,a3,b2,b3,b7,bad62,c,d2,d6,n,n3,p,plusaug31,plusaug89,plusparA2,pluspolar62.1,q4,r7,r9,s3,score62,x,trivial⟩
      ·exact FQ.f21 frk19 6 ⟨F,M,N,U,a4,b0,b3,b4,bad62,c,d2,e0,m4,n,p,plusaug89,pluspolar62.2,plusrootb157,q4,r9,score62,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 30 ⟨c,plusaug89,trivial⟩
      ·rcases I with I|I|I
       ·exact FQ.f24 frk25 17 ⟨A,I,N,Q,U,a1,a3,a4,b0,b2,b7,bad62,c,d2,d6,e1,n,n3,p,pluspolar62.1,q4,r7,r9,s3,score62,trivial⟩
       ·exact FQ.f23 frk23 18 ⟨F,I,N,Q,U,a1,a3,b0,b2,b3,b7,bad62,c,d6,e1,n3,p,plusaug89,pluspolar62.1,r7,r9,s3,score62,trivial⟩
       ·exact FQ.f24 frk25 18 ⟨F,I,N,U,a1,a3,a4,b0,b1,b2,b7,b9,bad62,c,d6,e1,e2,n3,p,pluspolar62.1,r7,r9,s3,score62,trivial⟩
      ·exact FQ.f22 frk21 14 ⟨B,C,F,N,Q,U,a3,a4,b0,b4,bad62,c,c8,e0,m4,n,p,plusaug89,plusrootb157,r7,r9,score62,trivial⟩
 ·rcases m4 with m4|m4
  ·rcases q4 with q4|q4
   ·rcases c with c|c|c
    ·exact FQ.f1 frk1 31 ⟨c,plusaug89,trivial⟩
    ·rcases I with I|I|I
     ·exact FQ.f25 frk26 26 ⟨A,B,C,I,M,N,Q,U,rowX63,a1,a4,a9,b4,b8,bad62,c,c8,c9,d6,e9,m4,p,plusaug89,q4,s3,trivial⟩
     ·exact FQ.f7 frk7 8 ⟨I,U,a1,c,d6,plusaug20,plusaug89,s3,trivial⟩
     ·exact FQ.f26 frk27 7 ⟨A,B,C,F,I,L,N,U,rowX63,a1,a4,b0,b1,b8,b9,bad62,c,c8,c9,d6,e1,e9,m4,plusaug89,q4,s3,score61,trivial⟩
    ·exact FQ.f24 frk25 19 ⟨A,B,C,F,N,Q,U,a4,a9,b0,b4,bad62,c,c8,c9,d6,e9,m4,p,plusaug89,plusrootb157,q4,s3,score62,x,trivial⟩
   ·rcases l9 with l9|l9
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 32 ⟨c,plusaug89,trivial⟩
     ·rcases I with I|I|I
      ·exact FQ.f23 frk23 19 ⟨A,F,I,Q,U,a1,a3,a4,a9,b0,b4,b8,bad62,c,c9,d6,l9,m4,p,plusaug89,r,s3,x,trivial⟩
      ·exact FQ.f23 frk23 20 ⟨C,F,I,Q,U,rowX63,a1,a4,a9,b7,bad62,c,c8,d2,d6,l9,n,n3,plusaug23,plusaug89,q4,s3,w,trivial⟩
      ·exact FQ.f23 frk23 21 ⟨F,I,L,M,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,l9,m4,plusaug89,r,s3,score61,trivial⟩
     ·exact FQ.f21 frk19 7 ⟨F,Q,U,a4,a9,b0,b3,bad62,c,d2,d6,l9,n,p,plusaug89,plusrootb157,q4,s3,score62,w,x,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 33 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f23 frk23 22 ⟨A,B,C,F,N,U,a1,a3,a4,a9,b4,b8,bad62,c,c9,j,l9,m4,n,plusrootb157,r7,score61,w,x,trivial⟩
     ·exact FQ.f19 frk16 15 ⟨A,F,M,N,U,a3,a4,a9,b4,b8,bad62,c,j,l9,plusrootb157,r7,score61,w,x,trivial⟩
  ·rcases q2 with q2|q2
   ·rcases q4 with q4|q4
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 34 ⟨c,plusaug89,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f25 frk26 27 ⟨A,B,C,N,Q,U,a1,a4,b1,b4,b9,bad62,c,c8,d6,e9,p,plusaug23,plusaug31,q2,q4,r7,s3,score62,w,x,trivial⟩
      ·exact FQ.f7 frk7 9 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
     ·exact FQ.f24 frk25 20 ⟨A,B,C,F,N,Q,U,rowX63,a4,a9,b0,b4,bad62,c,c8,d6,e0,e1,e9,m4,p,plusrootb157,q4,s3,score62,trivial⟩
    ·rcases plusaug18 with plusaug18|plusaug18
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 35 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f23 frk23 23 ⟨A,B,C,F,N,Q,U,a1,a4,b0,b8,bad62,c,c8,d6,n,p,plusaug18,plusaug89,pluspolar62,r7,s3,score62,x,trivial⟩
       ·exact FQ.f23 frk23 24 ⟨A,B,C,F,N,U,a4,b0,b8,bad62,c,c8,d6,e0,m4,n,p,plusaug18,plusaug89,pluspolar62,plusrootb157,s3,score62,x,trivial⟩
      ·rcases r9 with r9|r9
       ·rcases c with c|c|c
        ·exact FQ.f1 frk2 0 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f21 frk19 8 ⟨A,F,Q,U,a1,a4,a9,bad62,c,d2,d6,j,n,plusaug18,plusaug23,plusaug89,q2,q4,r9,s3,x,trivial⟩
        ·exact FQ.f14 frk13 0 ⟨A,U,a9,c,d6,e0,m4,plusaug18,plusaug89,pluspolar62.1,q2,r9,s3,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk2 1 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f21 frk19 9 ⟨F,M,N,Q,U,a1,a3,a4,b0,b1,b4,b8,b9,bad62,c,d6,plusaug18,r7,r9,s3,score62,trivial⟩
        ·exact FQ.f22 frk21 15 ⟨B,C,F,N,Q,U,a3,a4,b0,b4,bad62,c,c8,e0,m4,n,p,plusaug18,plusrootb157,r7,r9,score62,trivial⟩
     ·rcases r9 with r9|r9
      ·rcases c with c|c|c
       ·exact FQ.f1 frk2 2 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk25 21 ⟨F,N,Q,U,a1,a4,b2,b3,b4,b7,bad62,c,d2,d6,e1,j4,n,n3,p,plusaug18,q2,q4,r7,r9,s3,trivial⟩
       ·exact FQ.f24 frk25 22 ⟨C,F,N,U,a4,b0,b2,b3,b4,b7,bad62,c,c8,d2,d6,e1,e9,j4,n,n3,p,plusaug18,plusrootb157,r9,s3,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk2 3 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f23 frk23 25 ⟨B,C,F,N,Q,U,a1,a3,a4,b0,b4,bad62,c,c8,d6,e1,n,p,plusaug18,r7,r9,s3,score62,trivial⟩
       ·exact FQ.f21 frk19 10 ⟨B,C,F,N,U,a3,a4,b0,b4,bad62,c,c8,e1,n,p,plusaug18,plusaug89,plusrootb157,r7,r9,score62,trivial⟩
   ·exact FQ.f10 frk9 4 ⟨Q,U,a9,d6,plusaug20,plusrootb157,q2,r7,s3,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part37 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89
 ·exact FQ.f21 frk19 11 ⟨A,C,F,M,Q,a3,a4,a9,b0,b2,b7,bad62,c8,j,j4,n,n3,plusaug89,r7,score62,w,trivial⟩
 ·exact tree67NrFlat_part36 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B c8 r n3 C c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part38 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases r7 with r7|r7
 ·exact tree67NrFlat_part37 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B c8 r n3 C c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f18 frk15 1 ⟨F,M,Q,a3,a9,b2,b3,b7,bad62,c,d4,e1,j,j4,n3,old62,trivial⟩
  ·rcases plusaug89 with plusaug89|plusaug89
   ·exact FQ.f18 frk15 2 ⟨F,M,Q,a3,a9,b2,b3,b7,bad62,d4,e1,j,j4,n3,old62,plusaug89,trivial⟩
   ·rcases d6 with d6|d6
    ·rcases l9 with l9|l9
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f21 frk19 12 ⟨F,M,N,Q,U,a1,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,w,x,trivial⟩
      ·rcases n9 with n9|n9
       ·rcases q4 with q4|q4
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk2 4 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f20 frk17 23 ⟨N,Q,rowX63,a1,a3,a4,a9,b2,b7,b8,bad62,c,d2,e1,e9,n3,plusaug89,plusone62,plusparA2,trivial⟩
          ·exact FQ.f1 frk2 5 ⟨plusone62,plusparA2,trivial⟩
          ·exact FQ.f6 frk6 4 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
          ·exact FQ.f20 frk17 24 ⟨A,B,C,F,rowX63,a1,a3,a4,b8,bad62,c,c8,e1,e9,l9,plusaug31,plusaug89,plusone62,plusparA2,q4,score61,trivial⟩
          ·exact FQ.f3 frk4 17 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk4 18 ⟨a1,c,plusaug89,plusone62,trivial⟩
         ·exact FQ.f23 frk23 26 ⟨F,N,U,rowX63,a1,a3,b1,b2,b3,b7,b9,bad62,c,c0,d6,e1,n3,n9,plusaug23,plusaug31,plusparA2,r,s3,trivial⟩
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk2 6 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f23 frk23 27 ⟨Q,U,rowX63,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,e1,e9,n3,n9,plusaug31,plusaug89,plusone62,plusparA2,s3,trivial⟩
          ·exact FQ.f22 frk21 16 ⟨Q,U,rowX63,a1,a3,b1,b2,b3,b7,b9,bad62,c,d6,e1,n3,n9,plusaug23,plusaug31,plusone62,plusparA2,s3,score61,trivial⟩
          ·exact FQ.f6 frk6 5 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
          ·exact FQ.f22 frk21 17 ⟨F,U,rowX63,a1,a3,b1,b2,b3,b7,b9,bad62,c,d6,e1,n3,n9,plusaug31,plusaug89,plusone62,plusparA2,s3,score61,trivial⟩
          ·exact FQ.f3 frk4 19 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk4 20 ⟨a1,c,plusaug89,plusone62,trivial⟩
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·exact FQ.f20 frk17 25 ⟨F,N,Q,a1,a3,a4,a9,b2,b3,b7,b8,bad62,c,d2,n,n3,plusaug23,plusaug89,plusparA2,q4,w,trivial⟩
         ·exact FQ.f24 frk25 23 ⟨F,N,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,c0,d2,d6,n,n3,n9,plusaug31,plusparA2,q4,r,s3,score61,x,trivial⟩
         ·exact FQ.f23 frk23 28 ⟨F,Q,U,a1,a3,b1,b2,b3,b7,b9,bad62,c,d2,d6,n,n3,n9,plusaug23,plusaug31,plusaug89,plusparA2,q4,s3,w,trivial⟩
       ·exact FQ.f20 frk17 26 ⟨F,K,M,N,Q,U,a1,a3,bad62,c,d4,d6,e2,j4,n9,old62,r,s3,trivial⟩
     ·exact FQ.f18 frk15 3 ⟨A,F,M,N,Q,a1,a4,a9,b8,bad62,c,d2,e9,j,l9,score61,w,x,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases I with I|I|I
      ·exact FQ.f21 frk19 13 ⟨F,I,M,N,Q,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,x,trivial⟩
      ·exact FQ.f20 frk17 27 ⟨F,I,M,N,U,rowX63,a1,a3,a4,b8,bad62,c,d2,d6,e1,e9,plusaug31,s3,score61,trivial⟩
      ·exact FQ.f21 frk19 14 ⟨F,I,M,N,U,a1,a3,a4,b1,b8,b9,bad62,c,d2,d6,e9,plusaug31,s3,score61,x,trivial⟩
     ·exact FQ.f7 frk7 10 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
  ·exact FQ.f23 frk23 29 ⟨B,C,F,M,N,Q,U,a4,b3,b4,b7,b8,bad62,c,c8,d2,e9,n,n3,p,plusrootb157,r7,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part39 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ d)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB∨0≤ -2+a+o+T+4*g₁+rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·exact tree67NrFlat_part38 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 I c b4 A b7 b2 B c8 r n3 C K c0 F d2 e0 c9 e1 n9 e9 q2 r9 l9 q4 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug41 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f21 frk19 15 ⟨B,C,F,M,rowX63,a0,a4,a9,b1,b7,b9,bad62,c,c8,d4,e1,j,n,n3,p,plusrootb157,score61,trivial⟩
  ·exact FQ.f21 frk19 16 ⟨A,B,C,F,N,rowX63,a1,a4,a9,b8,bad62,c,c8,d2,e9,j,n,p,plusaug20,plusrootb157,score61,trivial⟩
  ·rcases d6 with d6|d6
   ·exact FQ.f23 frk23 30 ⟨A,B,C,L,M,N,Q,rowX63,a9,b0,b1,b7,b9,bad62,c,c0,c8,d6,e2,n,n3,plusaug23,plusrootb157,x,trivial⟩
   ·exact FQ.f23 frk23 31 ⟨A,B,C,L,M,N,U,a4,a9,b0,b4,b7,bad62,c,c8,d6,e2,n,n3,p,plusaug23,plusrootb157,score62,x,trivial⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
