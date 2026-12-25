import Mathlib.Tactic.Linarith
import ProximityPrize.Benchmark.BinaryTargetLower
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 2)) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 11 (.v 3))) (.mul 4 (.v 11))) (.v 4)) (.mul 28 (.v 12))) (.mul 6 (.v 7))) (.mul 3 (.v 5)))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 12))) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 10) (.v 11)) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 17))) (.v 1))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 16))) (.v 14))
private noncomputable def fr9:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 8))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 3))) (.mul 1 (.v 11))) (.mul 2 (.v 4))) (.mul 28 (.v 12))) (.mul 4 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 18))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 4))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 11)) (.v 4)) (.mul 18 (.v 12))) (.mul 4 (.v 7))) (.mul 2 (.v 5))) (.mul 2 (.v 18)))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 10))) (.v 11)) (.mul 4 (.v 15))) (.mul 2 (.v 17))) (.mul 2 (.v 0)))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 11))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 2)) (.mul 4 (.v 8))) (.mul 10 (.v 9))) (.v 10)) (.mul 4 (.v 3))) (.v 4)) (.mul 49 (.v 12))) (.mul 8 (.v 7))) (.mul 4 (.v 5))) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 18)))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.add (.add (.v 18) (.v 0)) (.v 6))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 20))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.v 13))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 21))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 8))) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 24 (.v 12))) (.mul 3 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 21))) (.mul 2 (.v 18)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 17))) (.mul 3 (.v 13)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.v 3) (.v 5))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 21)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 21))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 20))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 8))) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 24 (.v 12))) (.mul 3 (.v 5))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.mul 2 (.v 18)))
private noncomputable def fr31:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 16))) (.v 1))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 15))) (.v 13))
private noncomputable def fr35:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 1 (.v 10))) (.mul 2 (.v 4))) (.mul 28 (.v 11))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 20))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.v 10)) (.v 14)) (.v 16)) (.mul 2 (.v 20)))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 11)) (.v 19))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 4))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0)))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 3)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17)))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 16))) (.mul 3 (.v 12)))
private noncomputable def fr46:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.v 0)) (.v 6))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.v 17))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 18))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 19)) (.v 13)) (.v 14)) (.v 18))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr57:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 3))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 10)) (.v 3)) (.mul 18 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 4))) (.mul 2 (.v 15)))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.v 19))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 20))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 21)) (.v 13)) (.v 14)) (.v 20))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 1)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 11 (.v 2))) (.mul 4 (.v 10))) (.v 3)) (.mul 28 (.v 11))) (.mul 6 (.v 6))) (.mul 3 (.v 4)))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr70:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 13)) (.v 17))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 13))) (.v 12))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 11)) (.v 18))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 2)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.mul 2 (.v 15)))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.v 2) (.v 4))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.v 21))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 22))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 23)) (.v 14)) (.v 16)) (.v 22))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.v 23)
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 21))
private noncomputable def fr80:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 2)) (.v 10)) (.v 14)) (.v 16)) (.mul 2 (.v 20)))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 10)) (.v 3)) (.mul 18 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 2)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17)))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.v 0)) (.v 5))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 10))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 0)) (.v 18)) (.v 20))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 0)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.v 8)) (.mul 11 (.v 1))) (.mul 4 (.v 9))) (.v 2)) (.mul 28 (.v 10))) (.mul 6 (.v 5))) (.mul 3 (.v 3)))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr93:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 1))) (.mul 1 (.v 9))) (.mul 2 (.v 2))) (.mul 28 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 12)) (.v 15))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 8)) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.v 11))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 16))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 2))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 2)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 3))) (.mul 2 (.v 13)))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.v 1)) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 3 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.mul 2 (.v 13)))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr103:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.v 20))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.neg (.v 24))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 22)) (.v 14)) (.v 16)) (.v 21))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 24))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.v 22)
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 23))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 5)))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 19))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 7))) (.mul 10 (.v 8))) (.v 9)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 11))) (.mul 8 (.v 6))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 17)))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 21)) (.v 23))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.neg (.v 20))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 2)) (.v 10))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 24))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 5)))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 22)) (.v 24))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 20))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 10))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 5)))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.v 21))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 2) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 20))) (.mul 2 (.v 22)))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 22)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 14))) (.mul 4 (.v 20))) (.mul 2 (.v 22)))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 10) (.v 11)) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 16))) (.v 1))
private noncomputable def fr129:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 8))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 3))) (.mul 1 (.v 11))) (.mul 2 (.v 4))) (.mul 28 (.v 12))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 14)) (.v 19))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 10)) (.v 11)) (.v 4)) (.mul 18 (.v 12))) (.mul 4 (.v 7))) (.mul 2 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 10))) (.v 11)) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0)))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 8))) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 24 (.v 12))) (.mul 3 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 20))) (.mul 2 (.v 17)))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 16))) (.mul 3 (.v 13)))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 2)) (.mul 4 (.v 8))) (.mul 10 (.v 9))) (.v 10)) (.mul 4 (.v 3))) (.v 4)) (.mul 49 (.v 12))) (.mul 8 (.v 7))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 17)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.v 22))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 22))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.add (.k 1) (.v 18))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 21))) (.mul 2 (.v 6)))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 20))) (.mul 2 (.v 23)))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 23)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr142:FQ.R:=.le (.v 12) (.k 0)
private noncomputable def fr143:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.v 19))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 21)) (.v 14)) (.v 16)) (.v 20))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 20)) (.v 22))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 10))
private noncomputable def fr148:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 10))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 2)) (.mul 4 (.v 7))) (.mul 10 (.v 8))) (.v 9)) (.mul 4 (.v 3))) (.v 4)) (.mul 49 (.v 11))) (.mul 8 (.v 6))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 17)))
private noncomputable def fr151:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr152:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.neg (.k 1))
private noncomputable def fr154:FQ.R:=.le (.sub (.sub (.sub (.v 4) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.mul 4 (.v 5))) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.sub (.add (.sub (.add (.sub (.v 10) (.mul 1 (.v 4))) (.v 22)) (.mul 1 (.v 14))) (.v 16)) (.mul 1 (.v 21))) (.neg (.k 1))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 18)) (.v 11)) (.v 13)) (.v 17))
private noncomputable def fr157:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 1 (.v 9))) (.mul 2 (.v 3))) (.mul 28 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 12)) (.v 16))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 3))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 9))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 6))) (.mul 10 (.v 7))) (.v 8)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 10))) (.mul 8 (.v 5))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def fr163:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr164:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 9) (.mul 2 (.v 4)))
private noncomputable def fr165:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 0)) (.v 17)) (.v 19))
private noncomputable def fr167:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 10) (.mul 2 (.v 4)))
private noncomputable def fr168:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fr169:FQ.R:=.le (.sub (.sub (.add (.mul 2 (.v 12)) (.v 20)) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.neg (.k 2))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 21)) (.v 13)) (.v 15)) (.v 20))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr172:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr174:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 1 (.v 9))) (.mul 2 (.v 3))) (.mul 28 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr175:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 18))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr178:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr179:FQ.R:=.le (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 19)) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.v 10)) (.v 19)) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 11)) (.v 19)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 0)) (.v 20)) (.v 22))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.v 15))
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.mul 1 (.v 8))) (.mul 2 (.v 3))) (.mul 28 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr186:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr187:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr188:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 1 (.v 13))) (.mul 3 (.v 12))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 14))) (.k 1)
private noncomputable def fr189:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 11)) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.v 15)) (.neg (.k 4))
private noncomputable def fr190:FQ.R:=.le (.add (.mul 2 (.v 8)) (.v 15)) (.k 1)
private noncomputable def fr191:FQ.R:=.le (.add (.sub (.add (.sub (.mul 2 (.v 7)) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 0))) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.add (.add (.sub (.mul 8 (.v 11)) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.v 15))
private noncomputable def fr193:FQ.R:=.le (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 8 (.v 11))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.v 15)) (.neg (.k 4))
private noncomputable def fr194:FQ.R:=.le (.add (.sub (.add (.sub (.mul 2 (.v 9)) (.mul 1 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.k 0)
private noncomputable def fr195:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 20)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr196:FQ.R:=.le (.sub (.add (.v 17) (.v 21)) (.mul 4 (.v 18))) (.neg (.k 2))
private noncomputable def fr197:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr198:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 11)) (.v 14))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 2))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 8))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.mul 4 (.v 5))) (.mul 10 (.v 6))) (.v 7)) (.mul 4 (.v 1))) (.v 2)) (.mul 49 (.v 9))) (.mul 8 (.v 4))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def fr203:FQ.R:=.le (.add (.v 10) (.v 15)) (.k 0)
private noncomputable def fr204:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.v 12) (.v 15)) (.mul 4 (.v 13)))
private noncomputable def fr205:FQ.R:=.le (.sub (.mul 5 (.v 6)) (.mul 12 (.v 13))) (.k 4)
private noncomputable def fr206:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.v 1) (.v 3))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr209:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr210:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 16))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr213:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 1)
private noncomputable def fr214:FQ.R:=.le (.add (.v 12) (.v 18)) (.k 0)
private noncomputable def fr215:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.v 14) (.v 18)) (.mul 4 (.v 15)))
private noncomputable def fr216:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.mul 5 (.v 6)) (.mul 12 (.v 15)))
private noncomputable def fr217:FQ.R:=.le (.add (.sub (.sub (.add (.v 11) (.mul 2 (.v 17))) (.mul 8 (.v 3))) (.mul 14 (.v 4))) (.mul 14 (.v 15))) (.neg (.k 9))
private noncomputable def fr218:FQ.R:=.le (.sub (.sub (.mul 5 (.v 6)) (.mul 11 (.v 3))) (.mul 12 (.v 15))) (.k 4)
private noncomputable def fr219:FQ.R:=.le (.add (.mul 2 (.v 8)) (.v 17)) (.k 1)
private noncomputable def fr220:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 8) (.mul 2 (.v 3)))
private noncomputable def fr221:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 10)) (.v 17)) (.mul 4 (.v 3))) (.mul 4 (.v 4)))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 21)) (.v 13)) (.v 15)) (.v 20))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 18))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 15))) (.mul 3 (.v 12)))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 7))) (.mul 10 (.v 8))) (.v 9)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 11))) (.mul 8 (.v 6))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr227:FQ.R:=.le (.add (.sub (.add (.sub (.mul 2 (.v 9)) (.mul 1 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 19)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr229:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.add (.add (.sub (.add (.mul 2 (.v 7)) (.mul 8 (.v 13))) (.mul 4 (.v 15))) (.mul 4 (.v 0))) (.v 19))
private noncomputable def fr230:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.mul 5 (.v 8)) (.mul 12 (.v 17)))
private noncomputable def fr231:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.v 11)) (.v 19)) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.sub (.mul 5 (.v 8)) (.mul 11 (.v 4))) (.mul 12 (.v 17)))
private noncomputable def fr233:FQ.R:=.le (.sub (.v 0) (.mul 2 (.v 20))) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.sub (.sub (.add (.v 16) (.v 20)) (.mul 4 (.v 4))) (.mul 4 (.v 17))) (.neg (.k 1))
private noncomputable def fr235:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr236:FQ.R:=.le (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 11)) (.mul 2 (.v 21))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.v 19)) (.k 0)
private noncomputable def fr237:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 7) (.v 8)) (.v 20)) (.v 12)) (.v 14)) (.v 19))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 9))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr240:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.mul 1 (.v 8))) (.mul 2 (.v 3))) (.mul 28 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 17))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 5)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 14))) (.mul 3 (.v 10)))
private noncomputable def fr245:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.add (.add (.sub (.mul 8 (.v 12)) (.mul 4 (.v 14))) (.mul 4 (.v 0))) (.v 18))
private noncomputable def fr246:FQ.R:=.le (.add (.v 12) (.v 19)) (.k 0)
private noncomputable def fr247:FQ.R:=.le (.sub (.v 0) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr248:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 1)
private noncomputable def fr249:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.mul 1 (.v 9))) (.mul 1 (.v 18))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 0)) (.v 19)) (.v 21))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 10)) (.v 18))
private noncomputable def fr252:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 1))) (.mul 1 (.v 9))) (.mul 2 (.v 2))) (.mul 28 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 17))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.mul 4 (.v 6))) (.mul 10 (.v 7))) (.v 8)) (.mul 4 (.v 1))) (.v 2)) (.mul 49 (.v 10))) (.mul 8 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr255:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 2)) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 18)) (.mul 4 (.v 3))) (.mul 4 (.v 4)))
private noncomputable def fr256:FQ.R:=.le (.add (.v 13) (.v 19)) (.k 0)
private noncomputable def fr257:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.add (.v 15) (.v 19)) (.mul 4 (.v 3))) (.mul 4 (.v 16)))
private noncomputable def fr258:FQ.R:=.le (.sub (.sub (.sub (.v 2) (.mul 1 (.v 10))) (.mul 1 (.v 18))) (.mul 4 (.v 3))) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 11)) (.v 18)) (.mul 4 (.v 3))) (.mul 4 (.v 4)))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.v 10))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 4) (.v 5)) (.v 12)) (.v 8)) (.v 9)) (.v 11))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 9))) (.mul 3 (.v 7)))
private noncomputable def fr264:FQ.R:=.le (.add (.sub (.add (.sub (.mul 2 (.v 4)) (.mul 1 (.v 5))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 0))) (.k 0)
private noncomputable def fr265:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 1)) (.mul 3 (.v 6))) (.mul 2 (.v 7))) (.v 10)) (.mul 4 (.v 2))) (.mul 4 (.v 3)))
private noncomputable def fr266:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 9))) (.mul 4 (.v 0))) (.v 10))
private noncomputable def fr267:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 0) (.mul 2 (.v 11)))
private noncomputable def fr268:FQ.R:=.le (.sub (.sub (.sub (.v 1) (.mul 1 (.v 6))) (.mul 1 (.v 10))) (.mul 4 (.v 2))) (.k 0)
private noncomputable def fr269:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 7)) (.v 10)) (.mul 4 (.v 2))) (.mul 4 (.v 3)))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr271:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.add (.add (.sub (.mul 8 (.v 13)) (.mul 4 (.v 15))) (.mul 4 (.v 0))) (.v 19))
private noncomputable def fr272:FQ.R:=.le (.add (.v 13) (.v 20)) (.k 0)
private noncomputable def fr273:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.v 16) (.v 20)) (.mul 4 (.v 17)))
private noncomputable def fr274:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.mul 5 (.v 7)) (.mul 12 (.v 17)))
private noncomputable def fr275:FQ.R:=.le (.add (.neg (.k 9)) (.k 1)) (.add (.sub (.sub (.add (.v 12) (.mul 2 (.v 19))) (.mul 8 (.v 4))) (.mul 14 (.v 5))) (.mul 14 (.v 17)))
private noncomputable def fr276:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.mul 1 (.v 10))) (.mul 1 (.v 19))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 20))
private noncomputable def fr278:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr279:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 4)) (.mul 3 (.v 12))) (.mul 2 (.v 13))) (.v 21)) (.mul 4 (.v 5))) (.mul 4 (.v 6)))
private noncomputable def fr280:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 15) (.v 22))
private noncomputable def fr281:FQ.R:=.le (.sub (.sub (.sub (.v 4) (.mul 1 (.v 12))) (.mul 1 (.v 21))) (.mul 4 (.v 5))) (.k 0)
private noncomputable def fr282:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 13)) (.v 21)) (.mul 4 (.v 5))) (.mul 4 (.v 6)))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 22)) (.v 23))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.v 18))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 8)) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.v 1))
private noncomputable def fr286:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 9))) (.mul 2 (.v 10))) (.v 18)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr287:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 16)))
private noncomputable def fr288:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 10)) (.v 18)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 10)) (.v 19))
private noncomputable def fr290:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.mul 2 (.v 8)) (.mul 1 (.v 9))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr291:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr294:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.v 9)) (.v 15)) (.k 0)
private noncomputable def fr295:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.mul 1 (.v 9))) (.mul 1 (.v 15))) (.mul 4 (.v 4))) (.k 0)
private noncomputable def fr296:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr297:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 4))) (.v 11)) (.v 20)) (.k 0)
private noncomputable def fr298:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 20)) (.k 1)
private noncomputable def fr299:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.add (.sub (.v 10) (.mul 1 (.v 4))) (.v 22)) (.mul 1 (.v 14))) (.v 16)) (.mul 1 (.v 21)))
private noncomputable def fr300:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.add (.sub (.add (.v 4) (.v 11)) (.mul 2 (.v 22))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 21))) (.v 20))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 5))
private noncomputable def fr302:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.v 4) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.mul 4 (.v 5)))
private noncomputable def fr303:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.mul 2 (.v 10)) (.v 20))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 23)) (.v 15)) (.v 17)) (.v 22))
private noncomputable def fr305:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 4))) (.v 12)) (.v 21))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 22)) (.v 24))
private noncomputable def fr307:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 11)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 19))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 20)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 14))) (.v 13))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 20))) (.mul 2 (.v 22)))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 22)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr314:FQ.R:=.le (.v 16) (.neg (.k 1))
private noncomputable def fr315:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul 4 (.v 9)) (.mul 5 (.v 10))) (.v 11)) (.v 4)) (.mul 8 (.v 12))) (.mul 4 (.v 7))) (.mul 8 (.v 15))) (.mul 2 (.v 18))) (.mul 4 (.v 17))) (.mul 5 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 5))) (.neg (.k 1))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 3)) (.v 11)) (.v 15)) (.v 17)) (.mul 2 (.v 21)))
private noncomputable def fr317:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul 4 (.v 9)) (.mul 5 (.v 10))) (.v 11)) (.v 4)) (.mul 8 (.v 12))) (.mul 4 (.v 7))) (.mul 8 (.v 15))) (.mul 2 (.v 18))) (.mul 4 (.v 17))) (.mul 5 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 5)))
private noncomputable def fr318:FQ.R:=.le (.v 18) (.neg (.k 1))
private noncomputable def fr319:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def fr320:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 18)
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr322:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr323:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 18))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 1)) (.v 8)) (.v 12)) (.v 14)) (.mul 2 (.v 18)))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 7)) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.v 10))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 17))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 3))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 19)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr330:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr331:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr332:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 15)
private noncomputable def fr333:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 9)
private noncomputable def fr334:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.v 4)) (.mul 8 (.v 12))) (.mul 4 (.v 7))) (.mul 2 (.v 18))) (.mul 5 (.v 13))) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr335:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 8)
private noncomputable def fr336:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 10)
private noncomputable def fr337:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 1 (.v 9))) (.mul 2 (.v 3))) (.mul 28 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr338:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 3)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr340:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 14))) (.mul 3 (.v 13))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 15))) (.k 1)
private noncomputable def fr341:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.v 3)) (.mul 8 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.mul 5 (.v 11))) (.mul 2 (.v 4)))
private noncomputable def fr342:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 4 (.v 10))) (.mul 1 (.v 3))) (.v 11)) (.v 4)) (.mul 6 (.v 12))) (.mul 5 (.v 15))) (.mul 1 (.v 18))) (.mul 3 (.v 17))) (.mul 4 (.v 13))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 19)))
private noncomputable def fr343:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 16)
private noncomputable def fr344:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 6)))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 22)))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 1) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 18))) (.mul 2 (.v 5)))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr349:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr350:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 12)) (.v 16))
private noncomputable def fr351:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 2)) (.v 10)) (.v 12)) (.v 13)) (.mul 2 (.v 18)))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 2)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.mul 2 (.v 14)))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 20)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.v 0)) (.v 5))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 6)))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.v 10)) (.v 14)) (.v 16)) (.mul 2 (.v 19)))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.v 0) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 8))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr361:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 1))) (.mul 1 (.v 9))) (.mul 2 (.v 2))) (.mul 28 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr362:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 1)) (.v 9)) (.v 12)) (.v 13)) (.mul 2 (.v 18)))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 2)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 3))) (.mul 2 (.v 14)))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.v 1)) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 3 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.mul 2 (.v 14)))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 13))) (.mul 3 (.v 11)))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 20)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.add (.k 1) (.v 17))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 21)))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 21)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 17))) (.mul 2 (.v 4)))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 1)) (.v 9)) (.v 12)) (.v 13)) (.mul 2 (.v 17)))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 9))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 5)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 0)))
private noncomputable def fr374:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 1 (.v 13))) (.mul 3 (.v 12))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr375:FQ.R:=.le (.k 0) (.add (.k 1) (.v 16))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 6))) (.mul 10 (.v 7))) (.v 8)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 10))) (.mul 8 (.v 5))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr377:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 17)))
private noncomputable def fr378:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.v 3)) (.mul 8 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 16))) (.mul 5 (.v 11))) (.mul 2 (.v 4))) (.neg (.k 1))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 3)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 4))) (.mul 2 (.v 16)))
private noncomputable def fr380:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.v 3)) (.mul 8 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 16))) (.mul 5 (.v 11))) (.mul 2 (.v 4)))
private noncomputable def fr381:FQ.R:=.le (.v 9) (.neg (.k 1))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 19)) (.v 12)) (.v 14)) (.v 18))
private noncomputable def fr383:FQ.R:=.le (.k 0) (.add (.k 1) (.v 15))
private noncomputable def fr384:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 1 (.v 9))) (.mul 2 (.v 3))) (.mul 28 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 13)) (.v 17))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 3)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 4))) (.mul 2 (.v 15)))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 6))) (.mul 10 (.v 7))) (.v 8)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 10))) (.mul 8 (.v 5))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr389:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 16)))
private noncomputable def fr390:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 9)
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 19))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 20)) (.v 13)) (.v 15)) (.v 19))
private noncomputable def fr393:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 10)
private noncomputable def fr394:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 2) (.v 4))
private noncomputable def fr395:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fr396:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 21)
private noncomputable def fr397:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 18)
private noncomputable def fr398:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fr399:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 17)))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 21))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 6)))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 21))) (.v 12)) (.mul 8 (.v 20)))
private noncomputable def fr403:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 3))) (.v 10)) (.v 4)) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 18)))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 21)) (.v 15)) (.v 17)) (.v 20))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 20)) (.v 22))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 3))) (.mul 3 (.v 2)))
private noncomputable def fr410:FQ.R:=.le (.v 0) (.neg (.k 1))
private noncomputable def fr411:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 17))
private noncomputable def fr412:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 18)) (.v 13)) (.v 14)) (.v 17))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 14))) (.mul 3 (.v 12)))
private noncomputable def fr415:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 20)) (.v 13)) (.v 14)) (.v 19))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 21))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 23))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 23))) (.v 12)) (.mul 8 (.v 20)))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr421:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.k 0)
private noncomputable def fr422:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 13))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 8))
private noncomputable def fr425:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.v 1)) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 3 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.mul 2 (.v 11)))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 16))) (.mul 2 (.v 4)))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 4))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 21)) (.v 14)) (.v 16)) (.v 20))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.v 20))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 21)))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 8))) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 24 (.v 12))) (.mul 3 (.v 5))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17)))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 21)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 21)))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 21)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 20)) (.v 14)) (.v 16)) (.v 19))
private noncomputable def fr436:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 19)) (.v 21))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 22)) (.v 15)) (.v 17)) (.v 21))
private noncomputable def fr438:FQ.R:=.le (.sub (.v 5) (.mul 1 (.v 19))) (.neg (.k 1))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 21)) (.v 23))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 15))) (.mul 3 (.v 11)))
private noncomputable def fr442:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 0)) (.v 19)) (.v 21))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 19))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 22))
private noncomputable def fr446:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 20))) (.mul 2 (.v 23)))
private noncomputable def fr447:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.mul 2 (.v 22))) (.v 13)) (.mul 8 (.v 21)))
private noncomputable def fr448:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 23)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.v 18))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 20)) (.v 12)) (.v 14)) (.v 19))
private noncomputable def fr451:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr452:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 1)) (.mul 4 (.v 7))) (.mul 10 (.v 8))) (.v 9)) (.mul 4 (.v 2))) (.v 3)) (.mul 49 (.v 11))) (.mul 8 (.v 6))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 21)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 11)) (.v 24)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 24))) (.v 12)) (.mul 8 (.v 20)))
private noncomputable def fr457:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 20))) (.mul 2 (.v 6)))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 10)) (.v 17))
private noncomputable def fr459:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 19)) (.v 11)) (.v 13)) (.v 18))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 0)) (.v 18)) (.v 20))
private noncomputable def fr461:FQ.R:=.le (.v 6) (.neg (.k 1))
private noncomputable def fr462:FQ.R:=.le (.add (.v 13) (.v 20)) (.neg (.k 1))
private noncomputable def fr463:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.v 14) (.v 20))
private noncomputable def fr464:FQ.R:=.le (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 1 (.v 13))) (.mul 4 (.v 1))) (.mul 8 (.v 20))) (.mul 8 (.v 5))) (.k 0)
private noncomputable def fr465:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr466:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def fr467:FQ.R:=.le (.add (.add (.sub (.v 15) (.mul 1 (.v 1))) (.mul 2 (.v 20))) (.mul 2 (.v 5))) (.neg (.k 1))
private noncomputable def fr468:FQ.R:=.le (.sub (.add (.v 17) (.v 20)) (.mul 3 (.v 18))) (.neg (.k 1))
private noncomputable def fr469:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 2)
private noncomputable def fr470:FQ.R:=.le (.add (.sub (.add (.v 15) (.v 16)) (.mul 1 (.v 1))) (.mul 2 (.v 21))) (.k 0)
private noncomputable def fr471:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 1 (.v 13))) (.mul 4 (.v 1))) (.mul 8 (.v 21))) (.mul 8 (.v 5)))
private noncomputable def fr472:FQ.R:=.le (.sub (.add (.v 17) (.v 21)) (.mul 3 (.v 18))) (.neg (.k 1))
private noncomputable def fr473:FQ.R:=.le (.add (.sub (.add (.v 15) (.v 16)) (.mul 1 (.v 1))) (.mul 2 (.v 20))) (.k 0)
private noncomputable def fr474:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 1 (.v 13))) (.mul 4 (.v 1))) (.mul 8 (.v 20))) (.mul 8 (.v 5)))
private noncomputable def fr475:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.v 17) (.v 20)) (.mul 3 (.v 18)))
private noncomputable def fr476:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.v 15) (.mul 1 (.v 1))) (.mul 2 (.v 20))) (.mul 2 (.v 5)))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr478:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.v 15) (.v 16)) (.mul 1 (.v 1))) (.mul 2 (.v 21)))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr480:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 11) (.mul 1 (.v 4))) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 17))) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr482:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr483:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 17))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 2)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 3))) (.mul 2 (.v 15)))
private noncomputable def fr485:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.v 4) (.mul 3 (.v 12))) (.mul 2 (.v 13))) (.mul 1 (.v 14)))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 22)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 23)))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 22))) (.v 12)) (.mul 8 (.v 20)))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.v 23))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 24)) (.v 13)) (.mul 4 (.v 22)))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 22))) (.mul 2 (.v 6)))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 21))) (.mul 2 (.v 25)))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.mul 2 (.v 24))) (.v 13)) (.mul 8 (.v 22)))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 25)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 10)) (.v 19)) (.v 11)) (.mul 4 (.v 17)))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.add (.k 1) (.v 13))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 8))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 20)))
private noncomputable def fr498:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 1))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 19))) (.v 11)) (.mul 8 (.v 17)))
private noncomputable def fr499:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 10)) (.v 17)) (.v 11)) (.mul 4 (.v 16)))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 1))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 17))) (.v 11)) (.mul 8 (.v 16)))
private noncomputable def fr501:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 2))) (.v 10)) (.v 3)) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 18)))
private noncomputable def fr502:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.v 5) (.mul 1 (.v 18)))
private noncomputable def fr503:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 9)
private noncomputable def fr504:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 11) (.mul 2 (.v 17))) (.v 13)) (.v 12)) (.v 10)) (.mul 2 (.v 15)))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 17))) (.v 13)) (.v 12)) (.v 10)) (.mul 2 (.v 15)))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 11) (.mul 2 (.v 16))) (.v 13)) (.v 12)) (.v 10)) (.mul 2 (.v 14)))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 16))) (.v 13)) (.v 12)) (.v 10)) (.mul 2 (.v 14)))
private noncomputable def fr508:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr509:FQ.R:=.le (.v 8) (.neg (.k 3))
private noncomputable def fr510:FQ.R:=.le (.v 20) (.k 0)
private noncomputable def fr511:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 8)
private noncomputable def fr512:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 16))) (.v 12)) (.v 11)) (.v 9)) (.mul 2 (.v 14)))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 10)) (.mul 2 (.v 16))) (.v 12)) (.v 11)) (.v 9)) (.mul 2 (.v 14)))
private noncomputable def fr515:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 20)
private noncomputable def fr516:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 20))) (.mul 2 (.v 6)))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 3)) (.v 11)) (.v 15)) (.v 17)) (.mul 2 (.v 20)))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 13))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 13))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr520:FQ.R:=.le (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.k 3)
private noncomputable def fr521:FQ.R:=.le (.sub (.sub (.v 12) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.neg (.k 3))
private noncomputable def fr522:FQ.R:=.le (.sub (.sub (.v 15) (.mul 1 (.v 4))) (.mul 2 (.v 18))) (.neg (.k 1))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 18))) (.mul 2 (.v 5)))
private noncomputable def fr524:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr525:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 10)) (.v 3)) (.mul 18 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 4))) (.mul 2 (.v 16)))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr527:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 14) (.mul 1 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr528:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.mul 3 (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 13)))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 19)) (.v 12)) (.v 13)) (.v 18))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 16))) (.mul 2 (.v 5)))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 10)) (.v 3)) (.mul 18 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr532:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 2)) (.v 10)) (.v 14)) (.v 16)) (.mul 2 (.v 19)))
private noncomputable def fr533:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 19))
private noncomputable def fr536:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 1))) (.mul 1 (.v 9))) (.mul 2 (.v 2))) (.mul 28 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr537:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 1))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 19))) (.v 11)) (.mul 8 (.v 18)))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 5 (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.v 9)) (.v 2)) (.mul 18 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 3))) (.mul 2 (.v 16)))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 15))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 13)))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 15))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 13)))
private noncomputable def fr541:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 4 (.v 10))) (.mul 1 (.v 3))) (.v 11)) (.v 4)) (.mul 6 (.v 12))) (.mul 5 (.v 15))) (.mul 1 (.v 18))) (.mul 3 (.v 17))) (.mul 4 (.v 13))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 19))) (.k 1)
private noncomputable def fr542:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fr543:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def fr544:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 20)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 20))) (.v 12)) (.mul 8 (.v 19)))
private noncomputable def fr546:FQ.R:=.le (.sub (.v 12) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr547:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr548:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 11) (.mul 2 (.v 17)))
private noncomputable def fr549:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 1) (.mul 2 (.v 18)))
private noncomputable def fr550:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 22)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 5)))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 22))) (.v 11)) (.mul 8 (.v 18)))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 20))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 20)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 21))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 21)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 21)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 23))
private noncomputable def fr559:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 23)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr560:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 24)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 2)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 11 (.v 3))) (.mul 4 (.v 10))) (.v 4)) (.mul 28 (.v 11))) (.mul 6 (.v 6))) (.mul 3 (.v 5)))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 23)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 20))) (.mul 2 (.v 5)))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 22)))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 22)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr566:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 10))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 22))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 22)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 19))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 19)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.v 1)) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 3 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.mul 2 (.v 15)))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 22)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 11))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 17))) (.mul 2 (.v 5)))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 2)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.mul 2 (.v 14)))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 18)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 20))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 20)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 22)))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 22))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 22)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 11)) (.v 23)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr584:FQ.R:=.le (.v 19) (.k 0)
private noncomputable def fr585:FQ.R:=.le (.sub (.add (.sub (.add (.sub (.v 10) (.mul 1 (.v 3))) (.v 22)) (.mul 1 (.v 14))) (.v 16)) (.mul 1 (.v 21))) (.neg (.k 1))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 25)))
private noncomputable def fr587:FQ.R:=.le (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 1 (.v 12))) (.mul 2 (.v 25))) (.neg (.k 1))
private noncomputable def fr588:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.mul 4 (.v 4))) (.mul 2 (.v 18))) (.neg (.k 2))
private noncomputable def fr589:FQ.R:=.le (.v 23) (.k 0)
private noncomputable def fr590:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr591:FQ.R:=.le (.v 19) (.neg (.k 1))
private noncomputable def fr592:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 4))) (.neg (.k 1))
private noncomputable def fr593:FQ.R:=.le (.add (.add (.v 8) (.v 15)) (.v 20)) (.neg (.k 1))
private noncomputable def fr594:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 0))) (.neg (.k 1))
private noncomputable def fr595:FQ.R:=.le (.sub (.add (.v 1) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr596:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 1 (.v 13))) (.mul 3 (.v 12))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 14)))
private noncomputable def fr597:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 0)))
private noncomputable def fr598:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.v 8)) (.mul 2 (.v 3))) (.mul 28 (.v 9))) (.mul 2 (.v 11))) (.mul 2 (.v 13))) (.mul 4 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr599:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 2))) (.v 10)) (.v 3)) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 18)))
private noncomputable def fr600:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr601:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 7)) (.v 14)) (.v 8)) (.mul 4 (.v 13)))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 6))) (.mul 4 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 14)) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 9))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 11)) (.v 13))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr608:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr609:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 5)
private noncomputable def fr610:FQ.R:=.le (.sub (.v 0) (.mul 8 (.v 3))) (.neg (.k 7))
private noncomputable def fr611:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 4 (.v 12))) (.mul 1 (.v 8))) (.mul 2 (.v 15)))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 11)) (.v 22)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr613:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 1 (.v 10))) (.mul 2 (.v 3))) (.mul 28 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr614:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.v 2)) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 18))) (.mul 2 (.v 16)))
private noncomputable def fr615:FQ.R:=.le (.v 18) (.k 0)
private noncomputable def fr616:FQ.R:=.le (.add (.neg (.k 7)) (.k 1)) (.sub (.v 1) (.mul 8 (.v 4)))
private noncomputable def fr617:FQ.R:=.le (.sub (.add (.v 14) (.v 0)) (.mul 1 (.v 20))) (.neg (.k 6))
private noncomputable def fr618:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def fr619:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr620:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 9)) (.v 18)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr621:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 19)))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 18)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr624:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr625:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 6)
private noncomputable def fr626:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 1 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def fr627:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.v 8)) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 4 (.v 3))) (.mul 2 (.v 15)))
private noncomputable def fr628:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.mul 1 (.v 1))) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 3 (.v 3))) (.k 0)
private noncomputable def fr629:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 9)) (.v 22)) (.v 10)) (.mul 4 (.v 18)))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 23)))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 22)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 8))
private noncomputable def fr633:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 6)
private noncomputable def fr634:FQ.R:=.le (.add (.neg (.k 6)) (.k 1)) (.sub (.add (.v 12) (.v 0)) (.mul 1 (.v 19)))
private noncomputable def fr635:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 1 (.v 10))) (.mul 2 (.v 23)))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 23)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 23))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 1)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.v 8)) (.mul 11 (.v 2))) (.mul 4 (.v 9))) (.v 3)) (.mul 28 (.v 10))) (.mul 6 (.v 5))) (.mul 3 (.v 4)))
private noncomputable def fr639:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 24)))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 23)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 19))
private noncomputable def fr642:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 2) (.mul 1 (.v 4)))
private noncomputable def fr643:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr644:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 1 (.v 11))) (.mul 2 (.v 24)))
private noncomputable def fr645:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.mul 1 (.v 2))) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 3 (.v 4))) (.k 0)
private noncomputable def fr646:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 24))) (.mul 4 (.v 12))) (.mul 1 (.v 13)))
private noncomputable def fr647:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.mul 4 (.v 15)) (.v 13))
private noncomputable def fr648:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.mul 1 (.v 12)))
private noncomputable def fr649:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.v 17) (.v 0)) (.mul 1 (.v 21)))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 25)))
private noncomputable def fr651:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 9) (.mul 1 (.v 3)))
private noncomputable def fr652:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 1 (.v 12))) (.mul 2 (.v 25)))
private noncomputable def fr653:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.mul 1 (.v 2))) (.mul 2 (.v 10))) (.mul 24 (.v 11))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 3 (.v 4)))
private noncomputable def fr654:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 22)
private noncomputable def fr655:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 11)) (.v 25)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 25)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr657:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 19)
private noncomputable def fr658:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.mul 1 (.v 11))) (.v 24)) (.mul 1 (.v 12))) (.mul 4 (.v 20)))
private noncomputable def fr659:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.v 19))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 20))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 20)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 21)))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 3)) (.v 8)) (.v 12)) (.v 14)) (.mul 2 (.v 18)))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr666:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 16)) (.neg (.k 2))
private noncomputable def fr667:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.v 0)) (.v 6))
private noncomputable def fr668:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 20))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 20)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr671:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr672:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.v 9)) (.v 13)) (.v 15)) (.mul 2 (.v 18)))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 4))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr675:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 17)))
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.v 0)) (.v 6))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 10)) (.v 20))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.neg (.v 21))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 21))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 19))) (.mul 2 (.v 6)))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 21)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 22)))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.v 9)) (.v 13)) (.v 15)) (.mul 2 (.v 19)))
private noncomputable def fr684:FQ.R:=.le (.sub (.v 13) (.mul 1 (.v 19))) (.k 0)
private noncomputable def fr685:FQ.R:=.le (.v 22) (.neg (.k 2))
private noncomputable def fr686:FQ.R:=.le (.sub (.sub (.v 13) (.mul 1 (.v 19))) (.mul 1 (.v 6))) (.neg (.k 2))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 19)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr689:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.v 13) (.mul 1 (.v 18))) (.mul 1 (.v 6)))
private noncomputable def fr690:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 9))) (.v 4)) (.v 13)) (.mul 1 (.v 15))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr691:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr692:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr693:FQ.R:=.le (.sub (.v 0) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr694:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr695:FQ.R:=.le (.add (.mul 4 (.v 13)) (.v 11)) (.neg (.k 1))
private noncomputable def fr696:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr697:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def fr698:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.v 20)
private noncomputable def fr699:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.v 12) (.mul 1 (.v 18))) (.mul 1 (.v 6)))
private noncomputable def fr700:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 8))) (.mul 2 (.v 12))) (.mul 1 (.v 13))) (.mul 2 (.v 14))) (.v 1)) (.k 0)
private noncomputable def fr701:FQ.R:=.le (.add (.add (.v 15) (.v 1)) (.v 6)) (.k 0)
private noncomputable def fr702:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr703:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr704:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr705:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 4))
private noncomputable def fr706:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 8))) (.v 4)) (.v 12)) (.mul 1 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr707:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 13) (.mul 1 (.v 18)))
private noncomputable def fr708:FQ.R:=.le (.sub (.v 7) (.mul 3 (.v 18))) (.k 4)
private noncomputable def fr709:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 8))) (.mul 2 (.v 1)))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.v 9)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 7))) (.v 6))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 7)) (.v 8))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr716:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.v 2) (.mul 3 (.v 8)))
private noncomputable def fr717:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr718:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 1)) (.v 8)) (.v 12)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr719:FQ.R:=.le (.sub (.v 5) (.mul 2 (.v 17))) (.k 3)
private noncomputable def fr720:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def fr721:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr722:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 1))) (.v 8)) (.v 2)) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 3))) (.mul 1 (.v 16)))
private noncomputable def fr723:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.v 0)) (.v 4))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 19))) (.mul 2 (.v 6)))
private noncomputable def fr725:FQ.R:=.le (.add (.k 3) (.k 1)) (.sub (.v 7) (.mul 2 (.v 19)))
private noncomputable def fr726:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr727:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.mul 4 (.v 11)) (.mul 1 (.v 12)))
private noncomputable def fr728:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.mul 4 (.v 14)) (.v 12))
private noncomputable def fr729:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 1) (.mul 1 (.v 10)))
private noncomputable def fr730:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 0) (.mul 1 (.v 1)))
private noncomputable def fr731:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr732:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.v 16) (.v 1)) (.v 6))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.neg (.v 22))
private noncomputable def fr734:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.sub (.add (.sub (.v 9) (.mul 1 (.v 10))) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 16))) (.v 1))
private noncomputable def fr735:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 17)))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.v 8))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.mul 2 (.v 4)))
private noncomputable def fr738:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 16))
private noncomputable def fr739:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.v 1)) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 3 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.mul 2 (.v 14)))
private noncomputable def fr740:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr741:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr742:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 18))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.v 4))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 0))
private noncomputable def fr745:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr746:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr747:FQ.R:=.le (.add (.add (.v 6) (.v 13)) (.v 17)) (.neg (.k 1))
private noncomputable def fr748:FQ.R:=.le (.sub (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.neg (.k 5))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.v 4))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 1))) (.v 5)) (.v 10)) (.v 6)) (.mul 4 (.v 9)))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 2)))
private noncomputable def fr752:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 5)) (.v 10)) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 7))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 4))
private noncomputable def fr756:FQ.R:=.le (.v 8) (.neg (.k 4))
private noncomputable def fr757:FQ.R:=.le (.add (.neg (.k 5)) (.k 1)) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr758:FQ.R:=.le (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 15))) (.mul 2 (.v 14))) (.mul 6 (.v 3))) (.mul 1 (.v 12))) (.k 6)
private noncomputable def fr759:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.v 13))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.v 6))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 7)) (.v 14)) (.v 8)) (.mul 4 (.v 12)))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 2 (.v 3)))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 9))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 10)) (.v 12))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 6))
private noncomputable def fr768:FQ.R:=.le (.add (.k 6) (.k 1)) (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 13))) (.mul 2 (.v 12))) (.mul 6 (.v 2))) (.mul 1 (.v 11)))
private noncomputable def fr769:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.mul 2 (.v 4)))
private noncomputable def fr770:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.v 6) (.v 12)) (.v 16))
private noncomputable def fr771:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 12 (.v 9))) (.mul 2 (.v 11))) (.mul 2 (.v 13))) (.mul 8 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.k 1)
private noncomputable def fr772:FQ.R:=.le (.v 12) (.neg (.k 3))
private noncomputable def fr773:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fr774:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr775:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.mul 1 (.v 1))) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 2 (.v 11))) (.mul 2 (.v 15))) (.mul 2 (.v 13))) (.mul 3 (.v 3))) (.k 0)
private noncomputable def fr776:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 11)) (.v 15))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.v 1)) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 3 (.v 3))) (.mul 2 (.v 10))) (.mul 2 (.v 14))) (.mul 2 (.v 12)))
private noncomputable def fr778:FQ.R:=.le (.add (.neg (.k 5)) (.k 1)) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 4)))
private noncomputable def fr779:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.v 11)
private noncomputable def fr780:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 11)
private noncomputable def fr781:FQ.R:=.le (.sub (.add (.v 0) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr782:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 1 (.v 8))) (.mul 2 (.v 2))) (.mul 12 (.v 9))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 8 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 15)))
private noncomputable def fr783:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 0) (.mul 2 (.v 9))) (.mul 1 (.v 10)))
private noncomputable def fr784:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 8)
private noncomputable def fr785:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.mul 1 (.v 1))) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 3 (.v 3)))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 9)) (.v 19)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr787:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 3) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr788:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr789:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 3)) (.v 11))
private noncomputable def fr790:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 17))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 3))) (.v 8))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.mul 2 (.v 6)))
private noncomputable def fr793:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 3)) (.v 8)) (.v 12)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr794:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 16)) (.neg (.k 1))
private noncomputable def fr795:FQ.R:=.le (.add (.sub (.mul 3 (.v 2)) (.mul 11 (.v 10))) (.mul 2 (.v 11))) (.neg (.k 1))
private noncomputable def fr796:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 16)) (.neg (.k 2))
private noncomputable def fr797:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 12))) (.v 13)) (.v 14)) (.mul 1 (.v 1))) (.mul 2 (.v 17))) (.neg (.k 1))
private noncomputable def fr798:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 16))
private noncomputable def fr799:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 17))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr802:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 17)) (.mul 4 (.v 9))) (.v 10))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 7)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 1))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 10))
private noncomputable def fr805:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.v 2)) (.v 7)) (.v 11)) (.v 13)) (.mul 2 (.v 16)))
private noncomputable def fr806:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 3))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 13))) (.mul 3 (.v 9)))
private noncomputable def fr808:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 6)) (.v 2)) (.mul 1 (.v 7))) (.mul 1 (.v 3))) (.mul 6 (.v 8))) (.mul 5 (.v 11))) (.mul 4 (.v 12))) (.v 14)) (.mul 3 (.v 13))) (.mul 4 (.v 9))) (.mul 3 (.v 0))) (.mul 4 (.v 16))) (.mul 2 (.v 4))) (.v 15)) (.neg (.k 1))
private noncomputable def fr809:FQ.R:=.le (.v 14) (.neg (.k 2))
private noncomputable def fr810:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 8))
private noncomputable def fr811:FQ.R:=.le (.sub (.v 6) (.mul 3 (.v 17))) (.k 0)
private noncomputable def fr812:FQ.R:=.le (.sub (.v 12) (.mul 1 (.v 17))) (.neg (.k 1))
private noncomputable def fr813:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.v 15)
private noncomputable def fr814:FQ.R:=.le (.add (.add (.v 15) (.v 1)) (.v 5)) (.k 0)
private noncomputable def fr815:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 2) (.mul 1 (.v 12))) (.v 13)) (.v 14)) (.mul 1 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr816:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 16)))
private noncomputable def fr817:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 2)) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.v 16))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 8))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 3))
private noncomputable def fr820:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 2)) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.v 16)) (.neg (.k 1))
private noncomputable def fr821:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def fr822:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 12) (.mul 1 (.v 17)))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.v 0)) (.v 5))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 2)) (.v 8)) (.v 12)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr825:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 16))) (.k 1)
private noncomputable def fr826:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 6) (.mul 3 (.v 17)))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 15))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 6))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 16))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 16)) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 6)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.v 1))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 2)) (.v 6)) (.v 10)) (.v 12)) (.mul 2 (.v 15)))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 12))) (.mul 3 (.v 8)))
private noncomputable def fr834:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 5)) (.v 2)) (.mul 1 (.v 6))) (.mul 1 (.v 3))) (.mul 6 (.v 7))) (.mul 5 (.v 10))) (.mul 4 (.v 11))) (.v 13)) (.mul 3 (.v 12))) (.mul 4 (.v 8))) (.mul 3 (.v 0))) (.mul 4 (.v 15))) (.mul 2 (.v 4))) (.v 14)) (.neg (.k 1))
private noncomputable def fr835:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 13)
private noncomputable def fr836:FQ.R:=.le (.sub (.v 10) (.mul 1 (.v 15))) (.neg (.k 1))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 19)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 9))
private noncomputable def fr839:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 3)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 17)) (.neg (.k 1))
private noncomputable def fr840:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr841:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.mul 1 (.v 9))) (.v 13)) (.mul 1 (.v 15))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr842:FQ.R:=.le (.add (.sub (.add (.v 7) (.mul 2 (.v 0))) (.mul 2 (.v 18))) (.mul 3 (.v 5))) (.neg (.k 2))
private noncomputable def fr843:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 13))) (.v 14)) (.v 15)) (.mul 1 (.v 1))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr844:FQ.R:=.le (.add (.v 3) (.v 5)) (.k 0)
private noncomputable def fr845:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.mul 1 (.v 10))) (.v 14)) (.mul 1 (.v 16))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr846:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 17)
private noncomputable def fr847:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.add (.v 7) (.mul 2 (.v 0))) (.mul 2 (.v 19))) (.mul 3 (.v 5)))
private noncomputable def fr848:FQ.R:=.le (.sub (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 6 (.v 1))) (.mul 12 (.v 19))) (.v 5)) (.v 6)) (.mul 1 (.v 18))) (.k 2)
private noncomputable def fr849:FQ.R:=.le (.add (.add (.v 17) (.v 1)) (.v 6)) (.k 0)
private noncomputable def fr850:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 14))) (.v 15)) (.v 16)) (.mul 1 (.v 1))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr851:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 9)) (.v 3)) (.mul 1 (.v 10))) (.mul 1 (.v 4))) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 4 (.v 15))) (.v 17)) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.v 18))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 18))
private noncomputable def fr853:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 3))) (.v 9))
private noncomputable def fr854:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 17))) (.k 1)
private noncomputable def fr855:FQ.R:=.le (.sub (.add (.v 2) (.mul 2 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr856:FQ.R:=.le (.add (.mul 4 (.v 14)) (.v 12)) (.neg (.k 1))
private noncomputable def fr857:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 13) (.mul 1 (.v 18)))
private noncomputable def fr858:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.mul 3 (.v 2)) (.mul 11 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr859:FQ.R:=.le (.sub (.v 11) (.mul 4 (.v 18))) (.k 2)
private noncomputable def fr860:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.v 5)) (.v 6)) (.mul 1 (.v 17)))
private noncomputable def fr861:FQ.R:=.le (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 15))) (.mul 3 (.v 11))) (.k 0)
private noncomputable def fr862:FQ.R:=.le (.add (.add (.v 16) (.v 1)) (.v 6)) (.k 0)
private noncomputable def fr863:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 3)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 17))
private noncomputable def fr864:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 13))) (.v 14)) (.v 15)) (.mul 1 (.v 1))) (.mul 2 (.v 18)))
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 9))
private noncomputable def fr866:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 19)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr867:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 2)) (.v 9)) (.v 13)) (.v 15)) (.mul 2 (.v 18)))
private noncomputable def fr868:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 17))) (.k 1)
private noncomputable def fr869:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 2)) (.mul 1 (.v 9))) (.mul 1 (.v 3))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 4))) (.v 17)) (.neg (.k 1))
private noncomputable def fr870:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.add (.v 6) (.mul 2 (.v 0))) (.mul 2 (.v 18))) (.mul 3 (.v 4)))
private noncomputable def fr871:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 6 (.v 1))) (.mul 12 (.v 18))) (.v 4)) (.v 5)) (.mul 1 (.v 17)))
private noncomputable def fr872:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 15))) (.mul 3 (.v 11)))
private noncomputable def fr873:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.v 0)) (.v 5))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 8)) (.v 17)) (.v 9)) (.mul 4 (.v 16)))
private noncomputable def fr875:FQ.R:=.le (.add (.v 2) (.v 4)) (.k 0)
private noncomputable def fr876:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 11) (.mul 1 (.v 16)))
private noncomputable def fr877:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 9) (.mul 4 (.v 16)))
private noncomputable def fr878:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 2) (.mul 1 (.v 11))) (.v 12)) (.v 13)) (.mul 1 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr879:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 7) (.v 3)) (.mul 1 (.v 8))) (.v 12)) (.mul 1 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr880:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 12))) (.v 13)) (.v 14)) (.mul 1 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr881:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.mul 4 (.v 13)) (.v 11))
private noncomputable def fr882:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 1) (.mul 2 (.v 9))) (.mul 1 (.v 10)))
private noncomputable def fr883:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 3) (.v 5))
private noncomputable def fr884:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 16)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr885:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.mul 1 (.v 8))) (.mul 2 (.v 3))) (.mul 28 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr886:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 5)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr887:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 1 (.v 2))) (.v 8)) (.v 3)) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 1 (.v 14))) (.mul 3 (.v 13))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 15))) (.k 1)
private noncomputable def fr888:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr889:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.mul 3 (.v 1)) (.mul 11 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr890:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 12))) (.v 13)) (.v 14)) (.mul 1 (.v 1))) (.mul 2 (.v 17)))
private noncomputable def fr891:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.v 15) (.v 1)) (.v 6))
private noncomputable def fr892:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 1)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.mul 1 (.v 8))) (.mul 2 (.v 3))) (.mul 28 (.v 9))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr893:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 12)) (.v 16))
private noncomputable def fr894:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 5)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr895:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 2)) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 4 (.v 12))) (.v 14)) (.mul 3 (.v 13))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 16))) (.mul 2 (.v 4))) (.v 15))
private noncomputable def fr896:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 26)) (.v 13)) (.mul 4 (.v 21)))
private noncomputable def fr897:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 24)) (.v 15)) (.v 17)) (.v 23))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 26))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.v 24)
private noncomputable def fr900:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 25))
private noncomputable def fr901:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 26)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr902:FQ.R:=.le (.add (.add (.v 9) (.v 16)) (.v 21)) (.neg (.k 1))
private noncomputable def fr903:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 23)) (.v 25))
private noncomputable def fr904:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 24)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 23)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr906:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.mul 1 (.v 9))) (.mul 2 (.v 4))) (.mul 28 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr907:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 18))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.v 3)) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 3 (.v 5))) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.mul 2 (.v 16)))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 25))
private noncomputable def fr910:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 25)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr911:FQ.R:=.le (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.mul 1 (.v 16))) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 5))) (.neg (.k 2))
private noncomputable def fr912:FQ.R:=.le (.sub (.add (.sub (.add (.sub (.v 11) (.mul 1 (.v 4))) (.v 23)) (.mul 1 (.v 15))) (.v 17)) (.mul 1 (.v 22))) (.neg (.k 1))
private noncomputable def fr913:FQ.R:=.le (.sub (.add (.v 19) (.mul 5 (.v 4))) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr914:FQ.R:=.le (.sub (.add (.sub (.v 9) (.mul 2 (.v 20))) (.mul 6 (.v 5))) (.mul 1 (.v 19))) (.k 1)
private noncomputable def fr915:FQ.R:=.le (.add (.v 12) (.v 21)) (.k 0)
private noncomputable def fr916:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 20) (.mul 5 (.v 5))) (.mul 1 (.v 19)))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 9))
private noncomputable def fr918:FQ.R:=.le (.add (.add (.v 23) (.v 19)) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr919:FQ.R:=.le (.sub (.add (.sub (.v 7) (.mul 2 (.v 18))) (.mul 6 (.v 5))) (.mul 1 (.v 17))) (.k 1)
private noncomputable def fr920:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 10) (.v 19))
private noncomputable def fr921:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 18) (.mul 5 (.v 5))) (.mul 1 (.v 17)))
private noncomputable def fr922:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 24))
private noncomputable def fr923:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 12)) (.v 24)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr924:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.sub (.v 9) (.mul 2 (.v 20))) (.mul 6 (.v 5))) (.mul 1 (.v 19)))
private noncomputable def fr925:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.mul 1 (.v 16))) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr926:FQ.R:=.le (.add (.k 4) (.k 1)) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 12))) (.mul 1 (.v 13))) (.mul 4 (.v 20))) (.mul 2 (.v 6)))
private noncomputable def fr927:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.v 25) (.v 21)) (.mul 4 (.v 5)))
private noncomputable def fr928:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.add (.sub (.sub (.v 11) (.mul 1 (.v 4))) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 17))) (.mul 1 (.v 1)))
private noncomputable def fr929:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.mul 1 (.v 15))) (.mul 2 (.v 16))) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr930:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 24)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr931:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr932:FQ.R:=.le (.sub (.add (.v 15) (.mul 4 (.v 20))) (.mul 1 (.v 5))) (.neg (.k 3))
private noncomputable def fr933:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 9) (.mul 1 (.v 4))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr934:FQ.R:=.le (.sub (.sub (.v 11) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr935:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.v 11) (.mul 4 (.v 19))) (.mul 2 (.v 5)))
private noncomputable def fr936:FQ.R:=.le (.add (.sub (.v 12) (.mul 16 (.v 19))) (.mul 4 (.v 5))) (.k 6)
private noncomputable def fr937:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 20)) (.v 12)) (.v 14)) (.v 19))
private noncomputable def fr938:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.v 1))
private noncomputable def fr939:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.mul 1 (.v 9))) (.mul 2 (.v 4))) (.mul 28 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr940:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 13)) (.v 18))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 2)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.v 3)) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 3 (.v 5))) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.mul 2 (.v 15)))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 14))) (.mul 3 (.v 11)))
private noncomputable def fr943:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.v 11) (.mul 4 (.v 18))) (.mul 2 (.v 5)))
private noncomputable def fr944:FQ.R:=.le (.sub (.sub (.v 2) (.mul 4 (.v 18))) (.mul 10 (.v 5))) (.neg (.k 2))
private noncomputable def fr945:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.sub (.add (.v 13) (.mul 4 (.v 18))) (.mul 1 (.v 5)))
private noncomputable def fr946:FQ.R:=.le (.add (.k 6) (.k 1)) (.add (.sub (.v 12) (.mul 16 (.v 19))) (.mul 4 (.v 5)))
private noncomputable def fr947:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.v 9)) (.mul 2 (.v 4))) (.mul 28 (.v 10))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.neg (.k 2))
private noncomputable def fr948:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.v 2) (.mul 4 (.v 18))) (.mul 10 (.v 5)))
private noncomputable def fr949:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.mul 28 (.v 5)) (.mul 1 (.v 16)))
private noncomputable def fr950:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.mul 1 (.v 10))) (.v 23)) (.mul 1 (.v 11))) (.mul 4 (.v 19)))
private noncomputable def fr951:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 2) (.mul 2 (.v 12))) (.mul 1 (.v 13)))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 15)) (.v 17)) (.v 5))
private noncomputable def fr953:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 23)))
private noncomputable def fr954:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.v 12)) (.mul 2 (.v 21))) (.mul 4 (.v 5)))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.v 12)) (.mul 2 (.v 20))) (.mul 4 (.v 5)))
private noncomputable def fr956:FQ.R:=.le (.add (.add (.v 8) (.v 15)) (.v 19)) (.neg (.k 1))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 15))
private noncomputable def fr958:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr959:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 15)) (.mul 4 (.v 9))) (.v 10))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 14))
private noncomputable def fr961:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr962:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 16)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr963:FQ.R:=.le (.v 0) (.neg (.k 2))
private noncomputable def fr964:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr965:FQ.R:=.le (.k 0) (.add (.v 3) (.v 4))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 21)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 22)))
private noncomputable def fr968:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 2)) (.mul 3 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 1 (.v 10))) (.mul 2 (.v 4))) (.mul 28 (.v 11))) (.mul 4 (.v 5))) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr969:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 19))
private noncomputable def fr970:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.v 0)
private noncomputable def fr971:FQ.R:=.le (.v 21) (.k 0)
private noncomputable def fr972:FQ.R:=.le (.v 22) (.k 1)
private noncomputable def fr973:FQ.R:=.le (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 15))) (.mul 3 (.v 12))) (.k 0)
private noncomputable def fr974:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 9) (.mul 1 (.v 10))) (.mul 2 (.v 13))) (.mul 1 (.v 14))) (.mul 2 (.v 15))) (.v 1)) (.k 0)
private noncomputable def fr975:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 13))) (.mul 3 (.v 9)))
private noncomputable def fr976:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 12))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 3))) (.mul 4 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 5)) (.v 12)) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr979:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 10))) (.v 1))
private noncomputable def fr980:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 7))
private noncomputable def fr981:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 11))
private noncomputable def fr982:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 10))) (.mul 3 (.v 6)))
private noncomputable def fr983:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 13)
private noncomputable def fr984:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr985:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 20)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr986:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.v 14))
private noncomputable def fr987:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 15))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 5))) (.mul 4 (.v 13))) (.mul 2 (.v 4)))
private noncomputable def fr990:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 15)) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr991:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr992:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr993:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 5) (.v 3)) (.mul 1 (.v 6))) (.v 10)) (.mul 1 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr994:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.mul 1 (.v 10))) (.v 19)) (.mul 1 (.v 11))) (.mul 4 (.v 17))) (.k 1)
private noncomputable def fr995:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.mul 1 (.v 9))) (.v 12)) (.mul 1 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr996:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 8) (.mul 1 (.v 9))) (.mul 2 (.v 12))) (.mul 1 (.v 13))) (.mul 2 (.v 14))) (.v 1)) (.k 0)
private noncomputable def fr997:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 0)
private noncomputable def fr998:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 13))) (.v 12)) (.mul 2 (.v 19))) (.mul 4 (.v 5)))
private noncomputable def fr999:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.v 10)) (.v 13)) (.v 15)) (.mul 2 (.v 18)))
private noncomputable def fr1000:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.mul 1 (.v 11))) (.v 20)) (.mul 1 (.v 12))) (.mul 4 (.v 18))) (.k 1)
private noncomputable def fr1001:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.v 11)) (.mul 2 (.v 19))) (.mul 4 (.v 5)))
private noncomputable def fr1002:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.mul 1 (.v 10))) (.v 20)) (.mul 1 (.v 11))) (.mul 4 (.v 18)))
private noncomputable def fr1003:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 9) (.v 4)) (.mul 1 (.v 10))) (.v 20)) (.mul 1 (.v 11))) (.mul 4 (.v 18))) (.k 2)
private noncomputable def fr1004:FQ.R:=.le (.sub (.v 13) (.mul 1 (.v 18))) (.neg (.k 1))
private noncomputable def fr1005:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.mul 1 (.v 11))) (.v 21)) (.mul 1 (.v 12))) (.mul 4 (.v 19)))
private noncomputable def fr1006:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 14) (.mul 1 (.v 19)))
private noncomputable def fr1007:FQ.R:=.le (.add (.sub (.add (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.mul 1 (.v 10))) (.v 20)) (.mul 1 (.v 11))) (.mul 4 (.v 18))) (.k 2)
private noncomputable def fr1008:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.sub (.add (.sub (.add (.v 9) (.v 4)) (.mul 1 (.v 10))) (.v 20)) (.mul 1 (.v 11))) (.mul 4 (.v 18)))
private noncomputable def fr1009:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.sub (.add (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.mul 1 (.v 11))) (.v 21)) (.mul 1 (.v 12))) (.mul 4 (.v 19)))
private noncomputable def fr1010:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 2) (.mul 1 (.v 12)))
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 15))) (.mul 4 (.v 20))) (.mul 2 (.v 27)))
private noncomputable def fr1012:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 27)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1013:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 10) (.mul 1 (.v 4))) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 16))) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1014:FQ.R:=.le (.add (.add (.sub (.add (.sub (.v 12) (.mul 2 (.v 23))) (.mul 2 (.v 15))) (.mul 2 (.v 17))) (.mul 2 (.v 22))) (.v 21)) (.neg (.k 1))
private noncomputable def fr1015:FQ.R:=.le (.add (.add (.sub (.sub (.add (.v 12) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 1))) (.v 21)) (.neg (.k 1))
private noncomputable def fr1016:FQ.R:=.le (.sub (.sub (.sub (.v 4) (.mul 1 (.v 12))) (.mul 1 (.v 21))) (.mul 4 (.v 5))) (.neg (.k 1))
private noncomputable def fr1017:FQ.R:=.le (.add (.v 21) (.mul 4 (.v 5))) (.k 0)
private noncomputable def fr1018:FQ.R:=.le (.sub (.add (.sub (.v 15) (.mul 1 (.v 17))) (.v 22)) (.mul 2 (.v 5))) (.neg (.k 1))
private noncomputable def fr1019:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 21) (.mul 4 (.v 5)))
private noncomputable def fr1020:FQ.R:=.le (.add (.add (.sub (.sub (.add (.v 12) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 1))) (.v 21)) (.neg (.k 2))
private noncomputable def fr1021:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.sub (.add (.v 12) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 1))) (.v 21))
private noncomputable def fr1022:FQ.R:=.le (.add (.add (.sub (.sub (.add (.add (.v 4) (.v 12)) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 1))) (.v 21)) (.neg (.k 1))
private noncomputable def fr1023:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.v 4) (.mul 1 (.v 12))) (.mul 1 (.v 21))) (.mul 4 (.v 5)))
private noncomputable def fr1024:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 9) (.mul 1 (.v 4))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1025:FQ.R:=.le (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.v 4))) (.v 10)) (.mul 8 (.v 12))) (.mul 4 (.v 14))) (.mul 4 (.v 0))) (.v 17)) (.neg (.k 1))
private noncomputable def fr1026:FQ.R:=.le (.add (.add (.sub (.sub (.add (.v 10) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 1))) (.v 17)) (.neg (.k 1))
private noncomputable def fr1027:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 16))) (.k 1)
private noncomputable def fr1028:FQ.R:=.le (.add (.v 12) (.mul 4 (.v 5))) (.k 0)
private noncomputable def fr1029:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 4))) (.v 12)) (.v 21)) (.neg (.k 1))
private noncomputable def fr1030:FQ.R:=.le (.v 24) (.k 0)
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 21)) (.v 12)) (.v 14)) (.v 20))
private noncomputable def fr1032:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 23)))
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 13)) (.v 18))
private noncomputable def fr1034:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 11)) (.v 17))
private noncomputable def fr1035:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 23)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1036:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 19) (.mul 4 (.v 4)))
private noncomputable def fr1037:FQ.R:=.le (.add (.add (.mul 4 (.v 2)) (.v 11)) (.v 19)) (.k 1)
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 0)) (.v 20)) (.v 22))
private noncomputable def fr1039:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 19) (.mul 4 (.v 5)))
private noncomputable def fr1040:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.sub (.add (.v 10) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 1))) (.v 19))
private noncomputable def fr1041:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.sub (.v 11) (.mul 1 (.v 4))) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 17))) (.mul 1 (.v 1)))
private noncomputable def fr1042:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 12) (.mul 4 (.v 5)))
private noncomputable def fr1043:FQ.R:=.le (.add (.add (.mul 4 (.v 3)) (.v 12)) (.v 21)) (.k 1)
private noncomputable def fr1044:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.sub (.add (.v 12) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 1))) (.v 21))
private noncomputable def fr1045:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.sub (.v 12) (.mul 2 (.v 23))) (.mul 2 (.v 15))) (.mul 2 (.v 17))) (.mul 2 (.v 22))) (.v 21))
private noncomputable def fr1046:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.mul 4 (.v 3)) (.v 12)) (.v 21))
private noncomputable def fr1047:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.v 15) (.mul 1 (.v 17))) (.v 21)) (.mul 2 (.v 5)))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr1049:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 19))) (.mul 2 (.v 25)))
private noncomputable def fr1050:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 25)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1051:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 23)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 22)) (.v 13)) (.mul 4 (.v 21)))
private noncomputable def fr1053:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 21))) (.mul 2 (.v 6)))
private noncomputable def fr1054:FQ.R:=.le (.sub (.sub (.v 18) (.mul 2 (.v 4))) (.mul 2 (.v 17))) (.neg (.k 1))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 11)) (.v 23)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr1056:FQ.R:=.le (.add (.v 20) (.mul 4 (.v 4))) (.k 1)
private noncomputable def fr1057:FQ.R:=.le (.sub (.sub (.sub (.v 3) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.mul 4 (.v 4))) (.neg (.k 1))
private noncomputable def fr1058:FQ.R:=.le (.add (.v 19) (.mul 4 (.v 4))) (.k 1)
private noncomputable def fr1059:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.v 3) (.mul 1 (.v 10))) (.mul 1 (.v 19))) (.mul 4 (.v 4)))
private noncomputable def fr1060:FQ.R:=.le (.sub (.sub (.v 20) (.mul 2 (.v 18))) (.mul 1 (.v 4))) (.neg (.k 1))
private noncomputable def fr1061:FQ.R:=.le (.sub (.v 12) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1062:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 19) (.mul 2 (.v 4))) (.mul 2 (.v 18)))
private noncomputable def fr1063:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 12) (.mul 4 (.v 18)))
private noncomputable def fr1064:FQ.R:=.le (.sub (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 21))) (.v 20)) (.mul 7 (.v 4))) (.v 5)) (.mul 1 (.v 18))) (.k 1)
private noncomputable def fr1065:FQ.R:=.le (.sub (.v 5) (.mul 2 (.v 18))) (.k 1)
private noncomputable def fr1066:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 21))) (.v 20)) (.mul 7 (.v 4))) (.v 5)) (.mul 1 (.v 18)))
private noncomputable def fr1067:FQ.R:=.le (.sub (.add (.add (.sub (.add (.v 8) (.v 0)) (.mul 1 (.v 21))) (.mul 4 (.v 20))) (.mul 16 (.v 4))) (.mul 2 (.v 18))) (.k 4)
private noncomputable def fr1068:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 21) (.mul 2 (.v 19))) (.mul 1 (.v 4)))
private noncomputable def fr1069:FQ.R:=.le (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 3))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1070:FQ.R:=.le (.sub (.add (.add (.v 12) (.mul 2 (.v 20))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.k 1)
private noncomputable def fr1071:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.add (.add (.sub (.add (.v 8) (.v 0)) (.mul 1 (.v 21))) (.mul 4 (.v 20))) (.mul 16 (.v 4))) (.mul 2 (.v 18)))
private noncomputable def fr1072:FQ.R:=.le (.add (.add (.sub (.sub (.mul 3 (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 20))) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1073:FQ.R:=.le (.sub (.sub (.v 12) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.k 0)
private noncomputable def fr1074:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.v 3) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.mul 4 (.v 4)))
private noncomputable def fr1075:FQ.R:=.le (.sub (.v 16) (.mul 3 (.v 18))) (.k 1)
private noncomputable def fr1076:FQ.R:=.le (.sub (.v 5) (.mul 2 (.v 17))) (.k 1)
private noncomputable def fr1077:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 20))) (.v 19)) (.mul 7 (.v 4))) (.v 5)) (.mul 1 (.v 17)))
private noncomputable def fr1078:FQ.R:=.le (.add (.k 4) (.k 1)) (.sub (.add (.add (.sub (.add (.v 7) (.v 0)) (.mul 1 (.v 20))) (.mul 4 (.v 19))) (.mul 16 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr1079:FQ.R:=.le (.add (.add (.sub (.sub (.mul 3 (.v 10)) (.mul 2 (.v 11))) (.mul 1 (.v 19))) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1080:FQ.R:=.le (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 19)) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.k 2)
private noncomputable def fr1081:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.mul 1 (.v 20))) (.mul 6 (.v 19))) (.mul 25 (.v 4))) (.mul 2 (.v 17))) (.k 5)
private noncomputable def fr1082:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 18) (.mul 2 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr1083:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 20) (.mul 2 (.v 18))) (.mul 1 (.v 4)))
private noncomputable def fr1084:FQ.R:=.le (.sub (.v 15) (.mul 3 (.v 17))) (.k 1)
private noncomputable def fr1085:FQ.R:=.le (.sub (.add (.sub (.add (.sub (.v 9) (.mul 1 (.v 3))) (.v 21)) (.mul 1 (.v 13))) (.v 15)) (.mul 1 (.v 20))) (.neg (.k 1))
private noncomputable def fr1086:FQ.R:=.le (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 20))) (.mul 2 (.v 19))) (.mul 9 (.v 4))) (.v 17)) (.k 2)
private noncomputable def fr1087:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 14) (.mul 3 (.v 0))) (.mul 3 (.v 20))) (.mul 15 (.v 19))) (.mul 65 (.v 4))) (.v 17)) (.neg (.k 16))
private noncomputable def fr1088:FQ.R:=.le (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 10)) (.mul 2 (.v 21))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.v 19)) (.neg (.k 1))
private noncomputable def fr1089:FQ.R:=.le (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1090:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.v 12) (.mul 4 (.v 19))) (.mul 2 (.v 4)))
private noncomputable def fr1091:FQ.R:=.le (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 21))) (.mul 2 (.v 20))) (.mul 9 (.v 4))) (.v 18)) (.k 2)
private noncomputable def fr1092:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 15) (.mul 3 (.v 0))) (.mul 3 (.v 21))) (.mul 15 (.v 20))) (.mul 65 (.v 4))) (.v 18)) (.neg (.k 16))
private noncomputable def fr1093:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 2) (.mul 1 (.v 10))) (.v 3)) (.v 14)) (.mul 1 (.v 16))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr1094:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.mul 10 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 2))) (.v 3)) (.mul 25 (.v 11))) (.mul 8 (.v 6))) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 17))) (.mul 12 (.v 12))) (.mul 4 (.v 4))) (.neg (.k 1))
private noncomputable def fr1095:FQ.R:=.le (.add (.k 5) (.k 1)) (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.mul 1 (.v 21))) (.mul 6 (.v 20))) (.mul 25 (.v 4))) (.mul 2 (.v 18)))
private noncomputable def fr1096:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 11)) (.mul 2 (.v 22))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 21))) (.v 20))
private noncomputable def fr1097:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.mul 10 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 2))) (.v 3)) (.mul 25 (.v 11))) (.mul 8 (.v 6))) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 17))) (.mul 12 (.v 12))) (.mul 4 (.v 4)))
private noncomputable def fr1098:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul 4 (.v 8)) (.mul 5 (.v 9))) (.v 10)) (.v 3)) (.mul 8 (.v 11))) (.mul 4 (.v 6))) (.mul 8 (.v 14))) (.mul 2 (.v 17))) (.mul 4 (.v 16))) (.mul 5 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 4))) (.neg (.k 1))
private noncomputable def fr1099:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 12) (.mul 4 (.v 17)))
private noncomputable def fr1100:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.v 12) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr1101:FQ.R:=.le (.add (.k 5) (.k 1)) (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.mul 1 (.v 20))) (.mul 6 (.v 19))) (.mul 25 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr1102:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.add (.sub (.v 10) (.mul 1 (.v 3))) (.v 21)) (.mul 1 (.v 13))) (.v 15)) (.mul 1 (.v 20)))
private noncomputable def fr1103:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.mul 10 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 2))) (.v 3)) (.mul 25 (.v 11))) (.mul 8 (.v 6))) (.mul 2 (.v 13))) (.mul 1 (.v 14))) (.mul 2 (.v 16))) (.mul 12 (.v 12))) (.mul 4 (.v 4)))
private noncomputable def fr1104:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 2))) (.v 10)) (.v 3)) (.mul 6 (.v 11))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 17))) (.k 1)
private noncomputable def fr1105:FQ.R:=.le (.sub (.add (.add (.sub (.add (.add (.add (.v 16) (.mul 2 (.v 15))) (.mul 2 (.v 12))) (.mul 3 (.v 0))) (.mul 5 (.v 20))) (.mul 2 (.v 19))) (.mul 15 (.v 4))) (.mul 3 (.v 17))) (.k 5)
private noncomputable def fr1106:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.v 3) (.mul 1 (.v 11))) (.mul 1 (.v 19))) (.mul 4 (.v 4)))
private noncomputable def fr1107:FQ.R:=.le (.add (.add (.mul 2 (.v 10)) (.v 11)) (.v 19)) (.k 1)
private noncomputable def fr1108:FQ.R:=.le (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1109:FQ.R:=.le (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 20)) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.k 2)
private noncomputable def fr1110:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul 4 (.v 8)) (.mul 5 (.v 9))) (.v 10)) (.v 3)) (.mul 8 (.v 11))) (.mul 4 (.v 6))) (.mul 8 (.v 14))) (.mul 2 (.v 17))) (.mul 4 (.v 16))) (.mul 5 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 4)))
private noncomputable def fr1111:FQ.R:=.le (.sub (.sub (.add (.sub (.v 1) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.k 1)
private noncomputable def fr1112:FQ.R:=.le (.add (.k 5) (.k 1)) (.sub (.add (.add (.sub (.add (.add (.add (.v 17) (.mul 2 (.v 16))) (.mul 2 (.v 12))) (.mul 3 (.v 0))) (.mul 5 (.v 21))) (.mul 2 (.v 20))) (.mul 15 (.v 4))) (.mul 3 (.v 18)))
private noncomputable def fr1113:FQ.R:=.le (.add (.add (.mul 2 (.v 10)) (.v 11)) (.v 20)) (.k 1)
private noncomputable def fr1114:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 21)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr1115:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.v 11) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr1116:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.add (.sub (.v 1) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr1117:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.add (.sub (.v 2) (.mul 1 (.v 9))) (.v 3)) (.v 13)) (.mul 1 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr1118:FQ.R:=.le (.add (.neg (.k 16)) (.k 1)) (.add (.sub (.sub (.add (.sub (.v 14) (.mul 3 (.v 0))) (.mul 3 (.v 20))) (.mul 15 (.v 19))) (.mul 65 (.v 4))) (.v 17))
private noncomputable def fr1119:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.add (.add (.sub (.v 0) (.mul 1 (.v 20))) (.mul 2 (.v 19))) (.mul 9 (.v 4))) (.v 17))
private noncomputable def fr1120:FQ.R:=.le (.sub (.add (.add (.v 11) (.mul 2 (.v 19))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.k 1)
private noncomputable def fr1121:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 3 (.v 10))) (.mul 2 (.v 11))) (.v 19)) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr1122:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.sub (.sub (.mul 3 (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 20))) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def fr1123:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.add (.v 11) (.mul 2 (.v 19))) (.mul 4 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr1124:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.v 5) (.mul 2 (.v 18)))
private noncomputable def fr1125:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 21))
private noncomputable def fr1126:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 21)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr1127:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.v 14) (.mul 3 (.v 16)))
private noncomputable def fr1128:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 4 (.v 18)))
private noncomputable def fr1129:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr1130:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.mul 2 (.v 8)) (.v 9)) (.v 18))
private noncomputable def fr1131:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.v 19) (.mul 4 (.v 4)))
private noncomputable def fr1132:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr1133:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr1134:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 1))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 20))) (.v 11)) (.mul 8 (.v 19)))
private noncomputable def fr1135:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 21)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1136:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.mul 4 (.v 6))) (.mul 10 (.v 7))) (.v 8)) (.mul 4 (.v 1))) (.v 2)) (.mul 49 (.v 10))) (.mul 8 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr1137:FQ.R:=.le (.add (.sub (.sub (.add (.add (.mul 2 (.v 2)) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 1 (.v 11))) (.mul 2 (.v 21))) (.neg (.k 1))
private noncomputable def fr1138:FQ.R:=.le (.sub (.sub (.add (.sub (.mul 2 (.v 4)) (.mul 2 (.v 12))) (.v 13)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.neg (.k 1))
private noncomputable def fr1139:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr1140:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.add (.sub (.mul 2 (.v 2)) (.mul 2 (.v 10))) (.v 11)) (.mul 4 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr1141:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.mul 3 (.v 8)) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 10 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.mul 2 (.v 18))) (.mul 7 (.v 13))) (.mul 3 (.v 5))) (.neg (.k 1))
private noncomputable def fr1142:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.mul 3 (.v 8)) (.mul 6 (.v 9))) (.v 3)) (.mul 2 (.v 11))) (.mul 10 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.mul 2 (.v 18))) (.mul 7 (.v 13))) (.mul 3 (.v 5)))
private noncomputable def fr1143:FQ.R:=.le (.v 17) (.neg (.k 1))
private noncomputable def fr1144:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.mul 3 (.v 7)) (.mul 6 (.v 8))) (.v 3)) (.mul 2 (.v 10))) (.mul 10 (.v 11))) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 7 (.v 12))) (.mul 3 (.v 5)))
private noncomputable def fr1145:FQ.R:=.le (.add (.v 16) (.v 5)) (.k 0)
private noncomputable def fr1146:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 17) (.v 5))
private noncomputable def fr1147:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 21)) (.v 13)) (.mul 4 (.v 20)))
private noncomputable def fr1148:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.mul 2 (.v 21))) (.v 13)) (.mul 8 (.v 20)))
private noncomputable def fr1149:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 9))) (.mul 4 (.v 14))) (.mul 4 (.v 18))) (.mul 2 (.v 23)))
private noncomputable def fr1150:FQ.R:=.le (.v 15) (.neg (.k 4))
private noncomputable def fr1151:FQ.R:=.le (.add (.sub (.add (.sub (.v 7) (.mul 1 (.v 23))) (.mul 2 (.v 0))) (.mul 2 (.v 20))) (.mul 2 (.v 4))) (.neg (.k 2))
private noncomputable def fr1152:FQ.R:=.le (.sub (.sub (.v 8) (.mul 1 (.v 4))) (.mul 1 (.v 17))) (.k 3)
private noncomputable def fr1153:FQ.R:=.le (.sub (.v 7) (.mul 1 (.v 2))) (.k 0)
private noncomputable def fr1154:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 8 (.v 0)) (.mul 3 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.v 8)) (.mul 2 (.v 2))) (.mul 28 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 2 (.v 12)))
private noncomputable def fr1155:FQ.R:=.le (.add (.k 3) (.k 1)) (.sub (.sub (.v 6) (.mul 1 (.v 3))) (.mul 1 (.v 12)))
private noncomputable def fr1156:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.mul 1 (.v 1))) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.mul 2 (.v 11))) (.mul 3 (.v 3))) (.k 0)
private noncomputable def fr1157:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 22)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr1158:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 23)))
private noncomputable def fr1159:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.v 2)) (.mul 2 (.v 9))) (.mul 24 (.v 10))) (.mul 3 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.mul 2 (.v 16)))
private noncomputable def fr1160:FQ.R:=.le (.sub (.add (.v 1) (.mul 2 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1161:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr1162:FQ.R:=.le (.v 14) (.neg (.k 4))
private noncomputable def fr1163:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.add (.sub (.v 6) (.mul 1 (.v 23))) (.mul 2 (.v 0))) (.mul 2 (.v 20))) (.mul 2 (.v 4)))
private noncomputable def fr1164:FQ.R:=.le (.add (.neg (.k 4)) (.k 1)) (.v 15)
private noncomputable def fr1165:FQ.R:=.le (.add (.sub (.add (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.mul 1 (.v 11))) (.v 24)) (.mul 1 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1166:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.mul 1 (.v 11))) (.v 24)) (.mul 1 (.v 12))) (.mul 4 (.v 20)))
private noncomputable def fr1167:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 20)) (.v 10)) (.mul 4 (.v 18)))
private noncomputable def fr1168:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 3 (.v 14))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 16)) (.neg (.k 1))
private noncomputable def fr1169:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.v 5))
private noncomputable def fr1170:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 6))
private noncomputable def fr1171:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 1))
private noncomputable def fr1172:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 3))
private noncomputable def fr1173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr1174:FQ.R:=.le (.add (.add (.v 6) (.v 12)) (.v 16)) (.neg (.k 1))
private noncomputable def fr1175:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 2)) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 4 (.v 12))) (.v 14)) (.mul 3 (.v 13))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 16))) (.mul 2 (.v 4))) (.v 15))
private noncomputable def fr1176:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 8))
private noncomputable def fr1177:FQ.R:=.le (.v 21) (.neg (.k 2))
private noncomputable def fr1178:FQ.R:=.le (.sub (.v 12) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr1179:FQ.R:=.le (.sub (.v 12) (.mul 1 (.v 18))) (.neg (.k 1))
private noncomputable def fr1180:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 21)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr1181:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 22)))
private noncomputable def fr1182:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1183:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 8) (.mul 1 (.v 9))) (.mul 2 (.v 13))) (.mul 1 (.v 14))) (.mul 2 (.v 15))) (.v 1)) (.k 0)
private noncomputable def fr1184:FQ.R:=.le (.sub (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.mul 4 (.v 22))) (.mul 8 (.v 0))) (.mul 4 (.v 1))) (.k 0)
private noncomputable def fr1185:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 3)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.v 17)) (.neg (.k 1))
private noncomputable def fr1186:FQ.R:=.le (.sub (.add (.sub (.mul 2 (.v 13)) (.mul 2 (.v 19))) (.mul 2 (.v 5))) (.mul 1 (.v 6))) (.neg (.k 1))
private noncomputable def fr1187:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.mul 4 (.v 21))) (.mul 8 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr1188:FQ.R:=.le (.sub (.add (.sub (.sub (.mul 8 (.v 7)) (.mul 1 (.v 12))) (.mul 8 (.v 21))) (.mul 16 (.v 0))) (.mul 8 (.v 1))) (.k 1)
private noncomputable def fr1189:FQ.R:=.le (.sub (.v 13) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr1190:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.v 21)
private noncomputable def fr1191:FQ.R:=.le (.add (.add (.v 16) (.v 0)) (.v 6)) (.k 0)
private noncomputable def fr1192:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.sub (.sub (.mul 8 (.v 7)) (.mul 1 (.v 12))) (.mul 8 (.v 21))) (.mul 16 (.v 0))) (.mul 8 (.v 1)))
private noncomputable def fr1193:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 18))) (.neg (.k 1))
private noncomputable def fr1194:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1195:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 13) (.mul 1 (.v 19)))
private noncomputable def fr1196:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 3)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 3 (.v 15))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.v 17))
private noncomputable def fr1197:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 7) (.mul 2 (.v 19)))
private noncomputable def fr1198:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr1199:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 7) (.mul 2 (.v 19)))
private noncomputable def fr1200:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 8))) (.mul 2 (.v 12))) (.mul 1 (.v 13))) (.mul 2 (.v 14))) (.v 1))
private noncomputable def fr1201:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.v 15) (.v 0)) (.v 6))
private noncomputable def fr1202:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 19)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr1203:FQ.R:=.le (.sub (.add (.sub (.mul 2 (.v 12)) (.mul 2 (.v 17))) (.mul 2 (.v 5))) (.mul 1 (.v 6))) (.neg (.k 1))
private noncomputable def fr1204:FQ.R:=.le (.sub (.v 12) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr1205:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.mul 2 (.v 12)) (.mul 2 (.v 17))) (.mul 2 (.v 5))) (.mul 1 (.v 6)))
private noncomputable def fr1206:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 12) (.mul 1 (.v 17)))
private noncomputable def fr1207:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 3)) (.v 10))
private noncomputable def fr1208:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 10) (.v 4)) (.mul 1 (.v 11))) (.v 22)) (.mul 1 (.v 12))) (.mul 4 (.v 20))) (.neg (.k 1))
private noncomputable def fr1209:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 10) (.v 4)) (.mul 1 (.v 11))) (.v 20)) (.mul 1 (.v 12))) (.mul 4 (.v 19)))
private noncomputable def fr1210:FQ.R:=.le (.add (.v 11) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1211:FQ.R:=.le (.v 15) (.neg (.k 3))
private noncomputable def fr1212:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 15)
private noncomputable def fr1213:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 10) (.v 4)) (.mul 1 (.v 11))) (.v 22)) (.mul 1 (.v 12))) (.mul 4 (.v 20)))
private noncomputable def fr1214:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.v 11) (.mul 4 (.v 5)))
private noncomputable def fr1215:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 19))
private noncomputable def fr1216:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 20)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr1217:FQ.R:=.le (.sub (.v 13) (.mul 1 (.v 19))) (.neg (.k 1))
private noncomputable def fr1218:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 3))) (.v 10))
private noncomputable def fr1219:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 19))) (.k 1)
private noncomputable def fr1220:FQ.R:=.le (.add (.add (.sub (.add (.sub (.mul 2 (.v 9)) (.mul 1 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 19))) (.neg (.k 2))
private noncomputable def fr1221:FQ.R:=.le (.sub (.add (.sub (.v 1) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 17))) (.k 1)
private noncomputable def fr1222:FQ.R:=.le (.add (.v 16) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr1223:FQ.R:=.le (.v 1) (.neg (.k 1))
private noncomputable def fr1224:FQ.R:=.le (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.k 2)
private noncomputable def fr1225:FQ.R:=.le (.sub (.v 6) (.mul 3 (.v 17))) (.k 2)
private noncomputable def fr1226:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.add (.sub (.mul 2 (.v 7)) (.mul 1 (.v 8))) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0))) (.mul 2 (.v 17)))
private noncomputable def fr1227:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 7))
private noncomputable def fr1228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 7)) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr1229:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 4))
private noncomputable def fr1230:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.v 5)) (.v 6))
private noncomputable def fr1231:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr1232:FQ.R:=.le (.sub (.v 0) (.mul 4 (.v 6))) (.k 2)
private noncomputable def fr1233:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 1) (.mul 3 (.v 6)))
private noncomputable def fr1234:FQ.R:=.le (.add (.v 15) (.mul 2 (.v 4))) (.k 0)
private noncomputable def fr1235:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.mul 4 (.v 17))) (.mul 2 (.v 5)))
private noncomputable def fr1236:FQ.R:=.le (.sub (.add (.sub (.v 1) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.k 1)
private noncomputable def fr1237:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 2) (.mul 4 (.v 19)))
private noncomputable def fr1238:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.add (.sub (.mul 2 (.v 9)) (.mul 1 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 19)))
private noncomputable def fr1239:FQ.R:=.le (.sub (.add (.sub (.v 1) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 18))) (.k 1)
private noncomputable def fr1240:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 16) (.mul 2 (.v 5)))
private noncomputable def fr1241:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.add (.sub (.mul 2 (.v 8)) (.mul 1 (.v 9))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.mul 2 (.v 18)))
private noncomputable def fr1242:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.sub (.v 1) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 17)))
private noncomputable def fr1243:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.v 6) (.mul 2 (.v 18)))
private noncomputable def fr1244:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 9)) (.v 18)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr1245:FQ.R:=.le (.sub (.add (.v 2) (.mul 2 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1246:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 10))) (.mul 1 (.v 11))) (.mul 4 (.v 15))) (.mul 2 (.v 17))) (.mul 2 (.v 0)))
private noncomputable def fr1247:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 4 (.v 10))) (.mul 1 (.v 3))) (.v 11)) (.v 4)) (.mul 6 (.v 12))) (.mul 5 (.v 15))) (.mul 1 (.v 18))) (.mul 3 (.v 17))) (.mul 4 (.v 13))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 19)))
private noncomputable def fr1248:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1249:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 3))) (.v 10)) (.v 4)) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 18)))
private noncomputable def fr1250:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 25)) (.v 13)) (.mul 4 (.v 21)))
private noncomputable def fr1251:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 11) (.v 14)) (.v 16)) (.v 5))
private noncomputable def fr1252:FQ.R:=.le (.sub (.add (.sub (.sub (.add (.v 4) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 16))) (.v 1)) (.mul 2 (.v 5))) (.k 1)
private noncomputable def fr1253:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.sub (.sub (.add (.v 4) (.mul 2 (.v 15))) (.mul 1 (.v 16))) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr1254:FQ.R:=.le (.v 4) (.neg (.k 1))
private noncomputable def fr1255:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 13))) (.v 12)) (.mul 2 (.v 20))) (.mul 4 (.v 5)))
private noncomputable def fr1256:FQ.R:=.le (.sub (.v 22) (.mul 1 (.v 1))) (.k 2)
private noncomputable def fr1257:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 16))) (.mul 3 (.v 12)))
private noncomputable def fr1258:FQ.R:=.le (.sub (.sub (.add (.mul 2 (.v 14)) (.v 1)) (.mul 2 (.v 20))) (.mul 1 (.v 5))) (.neg (.k 1))
private noncomputable def fr1259:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 11))
private noncomputable def fr1260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 2))) (.mul 4 (.v 7))) (.mul 4 (.v 10))) (.mul 2 (.v 12)))
private noncomputable def fr1261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.v 11)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr1262:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 7))) (.v 8)) (.mul 2 (.v 9))) (.v 0))
private noncomputable def fr1263:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 6))
private noncomputable def fr1264:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 10))
private noncomputable def fr1265:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 5)))
private noncomputable def fr1266:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 12) (.mul 1 (.v 0)))
private noncomputable def fr1267:FQ.R:=.le (.sub (.v 1) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1268:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 14)) (.v 1)) (.mul 2 (.v 19))) (.mul 1 (.v 5)))
private noncomputable def fr1269:FQ.R:=.le (.sub (.sub (.add (.mul 2 (.v 14)) (.v 1)) (.mul 2 (.v 20))) (.mul 1 (.v 5))) (.neg (.k 2))
private noncomputable def fr1270:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.v 11)) (.mul 2 (.v 20))) (.mul 4 (.v 5)))
private noncomputable def fr1271:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 13)) (.v 1)) (.mul 2 (.v 19))) (.mul 1 (.v 5)))
private noncomputable def fr1272:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.v 17) (.v 0)) (.v 6))
private noncomputable def fr1273:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr1274:FQ.R:=.le (.sub (.sub (.add (.mul 2 (.v 14)) (.v 23)) (.mul 2 (.v 20))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1275:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr1276:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.v 11)) (.mul 2 (.v 19))) (.mul 4 (.v 5)))
private noncomputable def fr1277:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 12)) (.v 20)) (.mul 2 (.v 18))) (.mul 1 (.v 5)))
private noncomputable def fr1278:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.v 6) (.mul 1 (.v 20))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 18))) (.mul 1 (.v 5))) (.neg (.k 2))
private noncomputable def fr1279:FQ.R:=.le (.sub (.v 7) (.mul 3 (.v 18))) (.k 0)
private noncomputable def fr1280:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.v 7) (.v 13)) (.v 18))
private noncomputable def fr1281:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr1282:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr1283:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 13)) (.v 21)) (.mul 2 (.v 19))) (.mul 1 (.v 5)))
private noncomputable def fr1284:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 21))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 19))) (.mul 1 (.v 5))) (.neg (.k 2))
private noncomputable def fr1285:FQ.R:=.le (.sub (.v 8) (.mul 3 (.v 19))) (.k 0)
private noncomputable def fr1286:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1287:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.v 8) (.v 14)) (.v 19))
private noncomputable def fr1288:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 10))
private noncomputable def fr1289:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 1)))
private noncomputable def fr1290:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.v 10)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr1291:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 7)) (.v 9))
private noncomputable def fr1292:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 8))
private noncomputable def fr1293:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 2) (.mul 3 (.v 9)))
private noncomputable def fr1294:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 23))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 20))) (.mul 1 (.v 5))) (.neg (.k 2))
private noncomputable def fr1295:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.v 6) (.mul 1 (.v 20))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 18))) (.mul 1 (.v 5)))
private noncomputable def fr1296:FQ.R:=.le (.sub (.v 7) (.mul 3 (.v 18))) (.k 2)
private noncomputable def fr1297:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 6) (.mul 1 (.v 9))) (.mul 2 (.v 4))) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0))) (.neg (.k 2))
private noncomputable def fr1298:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 21))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 19))) (.mul 1 (.v 5)))
private noncomputable def fr1299:FQ.R:=.le (.sub (.v 8) (.mul 3 (.v 19))) (.k 2)
private noncomputable def fr1300:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 7) (.mul 1 (.v 10))) (.mul 2 (.v 4))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.neg (.k 2))
private noncomputable def fr1301:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 18))
private noncomputable def fr1302:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 17))) (.mul 2 (.v 6)))
private noncomputable def fr1303:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 18)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1304:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 16))) (.mul 2 (.v 19)))
private noncomputable def fr1305:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 19))) (.mul 2 (.v 0))) (.mul 1 (.v 1))) (.mul 2 (.v 17))) (.mul 1 (.v 5)))
private noncomputable def fr1306:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.add (.add (.sub (.v 7) (.mul 1 (.v 9))) (.mul 2 (.v 4))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1307:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 1))) (.v 5)) (.v 12)) (.v 6)) (.mul 4 (.v 11)))
private noncomputable def fr1308:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.mul 4 (.v 8))) (.mul 4 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr1309:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 9)) (.v 11))
private noncomputable def fr1310:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 10))
private noncomputable def fr1311:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 2))
private noncomputable def fr1312:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr1313:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.add (.mul 2 (.v 8)) (.v 13)) (.mul 2 (.v 11))) (.mul 1 (.v 2)))
private noncomputable def fr1314:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 3) (.mul 3 (.v 11)))
private noncomputable def fr1315:FQ.R:=.le (.sub (.v 0) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr1316:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 18)
private noncomputable def fr1317:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr1318:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.v 9))
private noncomputable def fr1319:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 17))) (.mul 2 (.v 21)))
private noncomputable def fr1320:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 7))) (.mul 4 (.v 1))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 2 (.v 18))) (.v 10)) (.mul 8 (.v 17)))
private noncomputable def fr1321:FQ.R:=.le (.sub (.v 14) (.mul 1 (.v 19))) (.neg (.k 1))
private noncomputable def fr1322:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 9)) (.v 3)) (.mul 1 (.v 10))) (.mul 1 (.v 4))) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 4 (.v 15))) (.v 17)) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.v 18)) (.neg (.k 1))
private noncomputable def fr1323:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 3))) (.v 10)) (.v 4)) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 18))) (.k 1)
private noncomputable def fr1324:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 5))) (.mul 4 (.v 14))) (.mul 2 (.v 3)))
private noncomputable def fr1325:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 4 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 0)))
private noncomputable def fr1326:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 4) (.mul 2 (.v 14)))
private noncomputable def fr1327:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 10) (.mul 1 (.v 14)))
private noncomputable def fr1328:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.v 0)) (.v 3))
private noncomputable def fr1329:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 4 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr1330:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1331:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 11))) (.mul 4 (.v 12))) (.v 14)) (.mul 3 (.v 13))) (.mul 4 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 15)) (.neg (.k 1))
private noncomputable def fr1332:FQ.R:=.le (.sub (.sub (.mul 2 (.v 13)) (.mul 6 (.v 17))) (.mul 1 (.v 5))) (.k 2)
private noncomputable def fr1333:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 7) (.mul 1 (.v 8))) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.mul 2 (.v 13))) (.v 1)) (.k 0)
private noncomputable def fr1334:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 11) (.mul 1 (.v 17)))
private noncomputable def fr1335:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.v 0)) (.v 6))
private noncomputable def fr1336:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 17)) (.v 10)) (.mul 4 (.v 16)))
private noncomputable def fr1337:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 17))
private noncomputable def fr1338:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 4 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr1339:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 17)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr1340:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 15))
private noncomputable def fr1341:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1342:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 6) (.mul 2 (.v 16)))
private noncomputable def fr1343:FQ.R:=.le (.sub (.v 2) (.mul 4 (.v 16))) (.k 2)
private noncomputable def fr1344:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.sub (.mul 2 (.v 14)) (.mul 6 (.v 16))) (.mul 1 (.v 4)))
private noncomputable def fr1345:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 12) (.mul 1 (.v 16)))
private noncomputable def fr1346:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 18)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr1347:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.v 2) (.mul 4 (.v 17)))
private noncomputable def fr1348:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 19)) (.v 10)) (.mul 4 (.v 18)))
private noncomputable def fr1349:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 25)) (.v 13)) (.mul 4 (.v 20)))
private noncomputable def fr1350:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 10)) (.v 22)) (.v 11)) (.mul 4 (.v 18)))
private noncomputable def fr1351:FQ.R:=.le (.sub (.v 14) (.mul 1 (.v 20))) (.k 0)
private noncomputable def fr1352:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 14) (.mul 1 (.v 20)))
private noncomputable def fr1353:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.v 3) (.mul 1 (.v 10))) (.mul 1 (.v 4))) (.mul 2 (.v 11))) (.mul 3 (.v 14))) (.mul 8 (.v 19))) (.mul 4 (.v 15))) (.v 17)) (.mul 3 (.v 16))) (.mul 6 (.v 12))) (.mul 4 (.v 22))) (.mul 3 (.v 0))) (.mul 4 (.v 20))) (.mul 2 (.v 5))) (.v 18)) (.neg (.k 1))
private noncomputable def fr1354:FQ.R:=.le (.add (.sub (.mul 4 (.v 16)) (.mul 3 (.v 12))) (.mul 4 (.v 5))) (.neg (.k 1))
private noncomputable def fr1355:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.mul 4 (.v 16)) (.mul 3 (.v 12))) (.mul 4 (.v 5)))
private noncomputable def fr1356:FQ.R:=.le (.sub (.add (.sub (.add (.mul 4 (.v 14)) (.mul 2 (.v 1))) (.mul 4 (.v 20))) (.v 5)) (.mul 3 (.v 6))) (.neg (.k 1))
private noncomputable def fr1357:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.add (.mul 4 (.v 14)) (.mul 2 (.v 1))) (.mul 4 (.v 20))) (.v 5)) (.mul 3 (.v 6)))
private noncomputable def fr1358:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 4 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr1359:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 12)) (.v 17))
private noncomputable def fr1360:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.v 2) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.mul 2 (.v 9))) (.mul 3 (.v 11))) (.mul 8 (.v 16))) (.mul 4 (.v 12))) (.v 14)) (.mul 3 (.v 13))) (.mul 6 (.v 10))) (.mul 4 (.v 18))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.v 15))
private noncomputable def fr1361:FQ.R:=.le (.sub (.v 2) (.mul 1 (.v 12))) (.neg (.k 1))
private noncomputable def fr1362:FQ.R:=.le (.add (.sub (.v 21) (.mul 4 (.v 12))) (.v 13)) (.neg (.k 1))
private noncomputable def fr1363:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 21) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr1364:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.neg (.k 1))
private noncomputable def fr1365:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr1366:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 8))
private noncomputable def fr1367:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 19) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr1368:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr1369:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 19) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1370:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 9)) (.v 19)) (.v 10)) (.mul 4 (.v 17)))
private noncomputable def fr1371:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 20)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1372:FQ.R:=.le (.sub (.v 20) (.mul 1 (.v 1))) (.k 1)
private noncomputable def fr1373:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 2))) (.v 7)) (.v 15)) (.v 8)) (.mul 4 (.v 14)))
private noncomputable def fr1374:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 1) (.mul 2 (.v 5))) (.mul 4 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr1375:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 5))) (.mul 4 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr1376:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 6)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.v 0))
private noncomputable def fr1377:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 13))
private noncomputable def fr1378:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 3))
private noncomputable def fr1379:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 15) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr1380:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.v 16) (.mul 1 (.v 0)))
private noncomputable def fr1381:FQ.R:=.le (.sub (.v 1) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr1382:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 19))) (.mul 2 (.v 6)))
private noncomputable def fr1383:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr1384:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 20) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1385:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 2) (.mul 1 (.v 12)))
private noncomputable def fr1386:FQ.R:=.le (.sub (.add (.add (.sub (.add (.add (.sub (.add (.sub (.v 8) (.mul 1 (.v 2))) (.mul 2 (.v 10))) (.mul 4 (.v 5))) (.mul 3 (.v 12))) (.v 14)) (.mul 1 (.v 13))) (.v 11)) (.v 0)) (.mul 1 (.v 15))) (.k 0)
private noncomputable def fr1387:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 5)))
private noncomputable def fr1388:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.add (.add (.sub (.mul 4 (.v 7)) (.mul 5 (.v 8))) (.v 9)) (.v 3)) (.mul 8 (.v 10))) (.mul 4 (.v 6))) (.mul 8 (.v 13))) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 5 (.v 11))) (.mul 4 (.v 0))) (.mul 2 (.v 4)))
private noncomputable def fr1389:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.add (.add (.sub (.add (.sub (.v 8) (.mul 1 (.v 2))) (.mul 2 (.v 10))) (.mul 4 (.v 6))) (.mul 3 (.v 13))) (.v 16)) (.mul 1 (.v 15))) (.v 11)) (.v 0)) (.mul 1 (.v 17)))
private noncomputable def fr1390:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 21))) (.v 11)) (.mul 8 (.v 18)))
private noncomputable def fr1391:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 9))
private noncomputable def fr1392:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 9)) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr1393:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 6))) (.v 7)) (.mul 2 (.v 8))) (.v 0))
private noncomputable def fr1394:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 7))) (.v 5))
private noncomputable def fr1395:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 8))) (.v 4)) (.v 3)) (.v 1)) (.mul 2 (.v 6)))
private noncomputable def fr1396:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 8))) (.v 4)) (.v 3)) (.v 1)) (.mul 2 (.v 6)))
private noncomputable def fr1397:FQ.R:=.le (.sub (.add (.v 13) (.v 10)) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1398:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 4 (.v 16))) (.mul 2 (.v 19)))
private noncomputable def fr1399:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.v 3)) (.v 8)) (.v 11)) (.v 13)) (.mul 2 (.v 17)))
private noncomputable def fr1400:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 10)) (.v 9)) (.v 7)) (.mul 2 (.v 11)))
private noncomputable def fr1401:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 13))) (.v 10)) (.v 9)) (.v 7)) (.mul 2 (.v 11)))
private noncomputable def fr1402:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 19)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1403:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.v 12) (.v 10)) (.mul 1 (.v 1)))
private noncomputable def fr1404:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 22)))
private noncomputable def fr1405:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 2)) (.v 9)) (.v 13)) (.v 15)) (.mul 2 (.v 19)))
private noncomputable def fr1406:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.v 9))
private noncomputable def fr1407:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 4 (.v 6))) (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 1)))
private noncomputable def fr1408:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 5)) (.v 4)) (.v 2)) (.mul 2 (.v 6)))
private noncomputable def fr1409:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 7))) (.v 5)) (.v 4)) (.v 2)) (.mul 2 (.v 6)))
private noncomputable def fr1410:FQ.R:=.le (.add (.sub (.v 6) (.mul 1 (.v 8))) (.v 1)) (.neg (.k 2))
private noncomputable def fr1411:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 2) (.v 0)) (.mul 1 (.v 3))) (.v 6)) (.mul 1 (.v 7))) (.mul 2 (.v 8))) (.k 0)
private noncomputable def fr1412:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 5))) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr1413:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 1)) (.v 6)) (.v 9)) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def fr1414:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 11))
private noncomputable def fr1415:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 2))
private noncomputable def fr1416:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 10))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr1417:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 10))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr1418:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1419:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.v 9) (.mul 1 (.v 12))) (.v 3))
private noncomputable def fr1420:FQ.R:=.le (.sub (.add (.v 0) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr1421:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.v 9)) (.v 12)) (.v 14)) (.mul 2 (.v 18)))
private noncomputable def fr1422:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 14))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr1423:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 14))) (.v 11)) (.v 10)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr1424:FQ.R:=.le (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 17)) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.v 11)) (.mul 2 (.v 20))) (.mul 2 (.v 1))) (.v 19)) (.k 1)
private noncomputable def fr1425:FQ.R:=.le (.add (.add (.sub (.add (.add (.v 4) (.mul 3 (.v 10))) (.mul 4 (.v 12))) (.mul 4 (.v 14))) (.mul 2 (.v 11))) (.v 19)) (.neg (.k 1))
private noncomputable def fr1426:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 16)))
private noncomputable def fr1427:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.v 10)) (.v 13)) (.v 15)) (.mul 2 (.v 19)))
private noncomputable def fr1428:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 15))) (.v 12)) (.v 11)) (.v 9)) (.mul 2 (.v 13)))
private noncomputable def fr1429:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 10)) (.mul 2 (.v 15))) (.v 12)) (.v 11)) (.v 9)) (.mul 2 (.v 13)))
private noncomputable def fr1430:FQ.R:=.le (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 18)) (.mul 2 (.v 14))) (.mul 4 (.v 15))) (.v 12)) (.mul 2 (.v 21))) (.mul 2 (.v 1))) (.v 20)) (.k 1)
private noncomputable def fr1431:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.add (.v 4) (.mul 3 (.v 11))) (.mul 4 (.v 13))) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.v 20))
private noncomputable def fr1432:FQ.R:=.le (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 7)) (.mul 3 (.v 4))) (.v 11)) (.mul 8 (.v 13))) (.mul 4 (.v 15))) (.mul 4 (.v 0))) (.v 20)) (.neg (.k 1))
private noncomputable def fr1433:FQ.R:=.le (.sub (.add (.v 2) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1434:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1435:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 4 (.v 9))) (.mul 1 (.v 3))) (.v 10)) (.v 4)) (.mul 6 (.v 11))) (.mul 5 (.v 13))) (.mul 1 (.v 16))) (.mul 3 (.v 15))) (.mul 4 (.v 12))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 17)))
private noncomputable def fr1436:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 5)))
private noncomputable def fr1437:FQ.R:=.le (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.v 4))) (.v 10)) (.mul 8 (.v 12))) (.mul 4 (.v 14))) (.mul 4 (.v 0))) (.v 16)) (.k 0)
private noncomputable def fr1438:FQ.R:=.le (.sub (.v 7) (.mul 3 (.v 15))) (.neg (.k 1))
private noncomputable def fr1439:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.v 7) (.v 13)) (.v 15))
private noncomputable def fr1440:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 8))) (.mul 1 (.v 9))) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr1441:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.mul 1 (.v 9))) (.v 12)) (.mul 1 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr1442:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 5))) (.mul 4 (.v 13))) (.mul 2 (.v 4)))
private noncomputable def fr1443:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 5))) (.mul 4 (.v 9))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr1444:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 6)) (.mul 2 (.v 9))) (.v 10)) (.mul 2 (.v 11))) (.v 0))
private noncomputable def fr1445:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 2)) (.v 6)) (.v 9)) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr1446:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 6))
private noncomputable def fr1447:FQ.R:=.le (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 12)) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.v 8)) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.v 14)) (.k 1)
private noncomputable def fr1448:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 8))) (.v 14))
private noncomputable def fr1449:FQ.R:=.le (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.k 4)
private noncomputable def fr1450:FQ.R:=.le (.add (.add (.sub (.add (.v 7) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.v 14)) (.mul 8 (.v 13))) (.neg (.k 2))
private noncomputable def fr1451:FQ.R:=.le (.sub (.add (.v 1) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr1452:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 5)))
private noncomputable def fr1453:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1454:FQ.R:=.le (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 14)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.v 10)) (.mul 2 (.v 17))) (.mul 2 (.v 1))) (.v 16)) (.k 1)
private noncomputable def fr1455:FQ.R:=.le (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.v 4))) (.v 9)) (.mul 8 (.v 11))) (.mul 4 (.v 13))) (.mul 4 (.v 0))) (.v 16)) (.k 0)
private noncomputable def fr1456:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 8) (.mul 1 (.v 4))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1457:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.sub (.add (.v 9) (.mul 4 (.v 11))) (.mul 4 (.v 13))) (.v 16)) (.mul 8 (.v 15)))
private noncomputable def fr1458:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1459:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 7) (.v 3)) (.mul 1 (.v 8))) (.v 11)) (.mul 1 (.v 13))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr1460:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr1461:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 12)) (.v 14))
private noncomputable def fr1462:FQ.R:=.le (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 5)) (.mul 3 (.v 3))) (.v 9)) (.mul 8 (.v 11))) (.mul 4 (.v 13))) (.mul 4 (.v 0))) (.v 15)) (.k 0)
private noncomputable def fr1463:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 6) (.mul 3 (.v 14)))
private noncomputable def fr1464:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 8) (.mul 1 (.v 3))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1465:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.v 9) (.mul 4 (.v 11))) (.mul 4 (.v 13))) (.v 15)) (.mul 8 (.v 14)))
private noncomputable def fr1466:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1467:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 5)) (.mul 2 (.v 7))) (.v 8)) (.mul 2 (.v 9))) (.v 1))
private noncomputable def fr1468:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 3)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 9))) (.mul 2 (.v 0)))
private noncomputable def fr1469:FQ.R:=.le (.add (.add (.mul 2 (.v 5)) (.v 6)) (.v 10)) (.k 1)
private noncomputable def fr1470:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 3)) (.mul 3 (.v 2))) (.v 6)) (.mul 8 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 0))) (.v 10))
private noncomputable def fr1471:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.sub (.v 5) (.mul 1 (.v 2))) (.mul 2 (.v 7))) (.v 8)) (.mul 2 (.v 9))) (.mul 1 (.v 1)))
private noncomputable def fr1472:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 10)) (.v 13))
private noncomputable def fr1473:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 6)
private noncomputable def fr1474:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.add (.v 2) (.mul 3 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 8))) (.v 14))
private noncomputable def fr1475:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.v 4) (.mul 3 (.v 13)))
private noncomputable def fr1476:FQ.R:=.le (.add (.k 4) (.k 1)) (.add (.add (.sub (.add (.mul 2 (.v 2)) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 13))) (.mul 2 (.v 3)))
private noncomputable def fr1477:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 8)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 1))
private noncomputable def fr1478:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 7))) (.v 8)) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1479:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 3 (.v 4))) (.v 9)) (.mul 8 (.v 11))) (.mul 4 (.v 13))) (.mul 4 (.v 0))) (.v 16))
private noncomputable def fr1480:FQ.R:=.le (.sub (.add (.v 2) (.mul 2 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1481:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr1482:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.v 2)) (.v 7)) (.v 10)) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def fr1483:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 13))
private noncomputable def fr1484:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr1485:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 7))
private noncomputable def fr1486:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 12))) (.v 9)) (.v 8)) (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr1487:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 12))) (.v 9)) (.v 8)) (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr1488:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.v 10) (.mul 1 (.v 14))) (.v 4))
private noncomputable def fr1489:FQ.R:=.le (.add (.add (.mul 2 (.v 7)) (.v 8)) (.v 15)) (.k 1)
private noncomputable def fr1490:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 13)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.v 9)) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.v 15))
private noncomputable def fr1491:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 6) (.mul 1 (.v 7))) (.mul 2 (.v 10))) (.mul 1 (.v 11))) (.mul 2 (.v 12))) (.v 0)) (.k 0)
private noncomputable def fr1492:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.mul 2 (.v 9)) (.v 10)) (.v 19))
private noncomputable def fr1493:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.v 10)) (.mul 2 (.v 18))) (.mul 4 (.v 4)))
private noncomputable def fr1494:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 14))) (.v 10)) (.v 9)) (.v 7)) (.mul 2 (.v 12)))
private noncomputable def fr1495:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 14))) (.v 10)) (.v 9)) (.v 7)) (.mul 2 (.v 12)))
private noncomputable def fr1496:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 7) (.v 2)) (.mul 1 (.v 8))) (.v 12)) (.mul 1 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1497:FQ.R:=.le (.add (.sub (.v 12) (.mul 1 (.v 17))) (.v 4)) (.neg (.k 2))
private noncomputable def fr1498:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.v 11)) (.mul 2 (.v 18))) (.mul 4 (.v 5)))
private noncomputable def fr1499:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.v 9)) (.v 12)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr1500:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 3))) (.v 9)) (.v 4)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 16)))
private noncomputable def fr1501:FQ.R:=.le (.add (.add (.sub (.add (.add (.v 2) (.mul 3 (.v 7))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 8))) (.v 13)) (.k 0)
private noncomputable def fr1502:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.add (.add (.v 3) (.mul 3 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 14))) (.mul 2 (.v 10))) (.v 18))
private noncomputable def fr1503:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.sub (.add (.sub (.v 1) (.mul 1 (.v 2))) (.mul 2 (.v 6))) (.mul 1 (.v 7))) (.mul 2 (.v 8))) (.v 0))
private noncomputable def fr1504:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 2) (.mul 2 (.v 11))) (.mul 1 (.v 12)))
private noncomputable def fr1505:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.v 11)) (.mul 2 (.v 19))) (.mul 4 (.v 4)))
private noncomputable def fr1506:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 11)) (.v 23)) (.v 14)) (.v 16)) (.v 22))
private noncomputable def fr1507:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 14))) (.v 13)) (.mul 2 (.v 21))) (.mul 4 (.v 5)))
private noncomputable def fr1508:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 3)) (.v 11)) (.v 14)) (.v 16)) (.mul 2 (.v 20)))
private noncomputable def fr1509:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 10) (.mul 1 (.v 11))) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 16))) (.v 1)) (.k 0)
private noncomputable def fr1510:FQ.R:=.le (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 11))) (.v 4)) (.v 14)) (.mul 1 (.v 16))) (.mul 2 (.v 20))) (.neg (.k 1))
private noncomputable def fr1511:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 8) (.v 9)) (.v 22)) (.v 13)) (.v 15)) (.v 21))
private noncomputable def fr1512:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 24))
private noncomputable def fr1513:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 24)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1514:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 9))) (.v 4)) (.v 13)) (.mul 1 (.v 15))) (.mul 2 (.v 19)))
private noncomputable def fr1515:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul 6 (.v 7)) (.v 9)) (.mul 6 (.v 4))) (.mul 10 (.v 10))) (.mul 10 (.v 13))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 6 (.v 15))) (.mul 7 (.v 11))) (.mul 6 (.v 0))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1516:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.mul 11 (.v 4)) (.mul 21 (.v 10))) (.mul 20 (.v 13))) (.mul 4 (.v 18))) (.mul 12 (.v 14))) (.mul 4 (.v 16))) (.mul 12 (.v 15))) (.mul 14 (.v 11))) (.mul 12 (.v 0))) (.v 20)) (.mul 12 (.v 19))) (.mul 8 (.v 5))) (.neg (.k 2))
private noncomputable def fr1517:FQ.R:=.le (.sub (.add (.v 14) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.neg (.k 2))
private noncomputable def fr1518:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 0)) (.v 21)) (.v 23))
private noncomputable def fr1519:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.sub (.mul 6 (.v 10)) (.mul 1 (.v 3))) (.mul 1 (.v 11))) (.mul 10 (.v 12))) (.mul 10 (.v 14))) (.mul 2 (.v 19))) (.mul 6 (.v 15))) (.mul 2 (.v 17))) (.mul 6 (.v 16))) (.mul 7 (.v 13))) (.mul 6 (.v 0))) (.mul 6 (.v 20))) (.mul 3 (.v 5))) (.neg (.k 2))
private noncomputable def fr1520:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul 6 (.v 9)) (.v 11)) (.mul 6 (.v 4))) (.mul 10 (.v 12))) (.mul 10 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 6 (.v 16))) (.mul 7 (.v 13))) (.mul 6 (.v 0))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1521:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.v 15) (.mul 4 (.v 20))) (.mul 2 (.v 5)))
private noncomputable def fr1522:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.sub (.mul 6 (.v 10)) (.mul 1 (.v 3))) (.mul 1 (.v 11))) (.mul 10 (.v 12))) (.mul 10 (.v 14))) (.mul 2 (.v 19))) (.mul 6 (.v 15))) (.mul 2 (.v 17))) (.mul 6 (.v 16))) (.mul 7 (.v 13))) (.mul 6 (.v 0))) (.mul 6 (.v 20))) (.mul 3 (.v 5)))
private noncomputable def fr1523:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.add (.mul 6 (.v 9)) (.v 3)) (.v 11)) (.mul 6 (.v 4))) (.mul 10 (.v 12))) (.mul 10 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 6 (.v 16))) (.mul 7 (.v 13))) (.mul 6 (.v 0))) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fr1524:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 9)) (.mul 4 (.v 10))) (.mul 1 (.v 3))) (.v 11)) (.v 4)) (.mul 6 (.v 12))) (.mul 5 (.v 14))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 4 (.v 13))) (.mul 3 (.v 0))) (.mul 2 (.v 5))) (.mul 1 (.v 18)))
private noncomputable def fr1525:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.mul 11 (.v 4)) (.mul 21 (.v 12))) (.mul 20 (.v 14))) (.mul 4 (.v 19))) (.mul 12 (.v 15))) (.mul 4 (.v 17))) (.mul 12 (.v 16))) (.mul 14 (.v 13))) (.mul 12 (.v 0))) (.v 21)) (.mul 12 (.v 20))) (.mul 8 (.v 5))) (.neg (.k 2))
private noncomputable def fr1526:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.sub (.mul 2 (.v 11)) (.mul 2 (.v 4))) (.mul 2 (.v 12))) (.mul 4 (.v 14))) (.v 13)) (.mul 2 (.v 21))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1527:FQ.R:=.le (.sub (.add (.sub (.add (.sub (.v 11) (.mul 1 (.v 4))) (.v 23)) (.mul 1 (.v 14))) (.v 16)) (.mul 1 (.v 22))) (.neg (.k 1))
private noncomputable def fr1528:FQ.R:=.le (.sub (.add (.add (.sub (.add (.add (.v 4) (.v 12)) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.v 21)) (.mul 4 (.v 20))) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr1529:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.sub (.mul 5 (.v 3)) (.mul 1 (.v 11))) (.mul 3 (.v 4))) (.mul 2 (.v 12))) (.mul 5 (.v 14))) (.mul 4 (.v 19))) (.mul 1 (.v 17))) (.mul 3 (.v 16))) (.mul 2 (.v 13))) (.mul 3 (.v 0))) (.mul 3 (.v 18))) (.neg (.k 2))
private noncomputable def fr1530:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.add (.sub (.v 3) (.mul 1 (.v 11))) (.v 4)) (.v 14)) (.mul 1 (.v 16))) (.mul 2 (.v 20)))
private noncomputable def fr1531:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.sub (.mul 6 (.v 7)) (.mul 1 (.v 2))) (.mul 1 (.v 8))) (.mul 10 (.v 9))) (.mul 10 (.v 11))) (.mul 2 (.v 16))) (.mul 6 (.v 12))) (.mul 2 (.v 14))) (.mul 6 (.v 13))) (.mul 7 (.v 10))) (.mul 6 (.v 0))) (.mul 6 (.v 17))) (.mul 3 (.v 4)))
private noncomputable def fr1532:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.sub (.mul 5 (.v 2)) (.mul 1 (.v 8))) (.mul 3 (.v 3))) (.mul 2 (.v 9))) (.mul 5 (.v 11))) (.mul 4 (.v 16))) (.mul 1 (.v 14))) (.mul 3 (.v 13))) (.mul 2 (.v 10))) (.mul 3 (.v 0))) (.mul 3 (.v 15)))
private noncomputable def fr1533:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.mul 1 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 0))) (.neg (.k 1))
private noncomputable def fr1534:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul 6 (.v 6)) (.v 8)) (.mul 6 (.v 3))) (.mul 10 (.v 9))) (.mul 10 (.v 11))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 6 (.v 13))) (.mul 7 (.v 10))) (.mul 6 (.v 0))) (.mul 4 (.v 4))) (.k 1)
private noncomputable def fr1535:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.mul 11 (.v 3)) (.mul 21 (.v 9))) (.mul 20 (.v 11))) (.mul 4 (.v 16))) (.mul 12 (.v 12))) (.mul 4 (.v 14))) (.mul 12 (.v 13))) (.mul 14 (.v 10))) (.mul 12 (.v 0))) (.v 18)) (.mul 12 (.v 17))) (.mul 8 (.v 4))) (.neg (.k 2))
private noncomputable def fr1536:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.mul 7 (.v 1)) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.v 2)) (.mul 2 (.v 8))) (.mul 24 (.v 9))) (.mul 3 (.v 4))) (.mul 2 (.v 11))) (.mul 2 (.v 16))) (.mul 2 (.v 14)))
private noncomputable def fr1537:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.v 22) (.mul 2 (.v 20))) (.v 5))
private noncomputable def fr1538:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 0)) (.v 22)) (.v 23))
private noncomputable def fr1539:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 6) (.v 7)) (.v 19)) (.v 10)) (.v 12)) (.v 18))
private noncomputable def fr1540:FQ.R:=.le (.sub (.add (.add (.sub (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.v 17)) (.mul 4 (.v 16))) (.mul 2 (.v 4))) (.k 0)
private noncomputable def fr1541:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.add (.sub (.sub (.sub (.mul 2 (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 10))) (.v 9)) (.mul 2 (.v 17))) (.mul 4 (.v 4)))
private noncomputable def fr1542:FQ.R:=.le (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 8)) (.mul 2 (.v 19))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 18))) (.v 17)) (.k 0)
private noncomputable def fr1543:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.sub (.add (.add (.v 3) (.mul 3 (.v 8))) (.mul 4 (.v 10))) (.mul 1 (.v 9))) (.mul 1 (.v 17))) (.mul 4 (.v 4)))
private noncomputable def fr1544:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 6) (.mul 1 (.v 7))) (.mul 2 (.v 10))) (.mul 1 (.v 11))) (.mul 2 (.v 12))) (.v 1)) (.k 0)
private noncomputable def fr1545:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.add (.add (.sub (.v 2) (.mul 1 (.v 7))) (.v 3)) (.v 10)) (.mul 1 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr1546:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 5)) (.mul 4 (.v 6))) (.mul 1 (.v 2))) (.v 7)) (.v 3)) (.mul 6 (.v 8))) (.mul 5 (.v 10))) (.mul 1 (.v 13))) (.mul 3 (.v 12))) (.mul 4 (.v 9))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 14)))
private noncomputable def fr1547:FQ.R:=.le (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul 6 (.v 5)) (.v 7)) (.mul 6 (.v 3))) (.mul 10 (.v 8))) (.mul 10 (.v 10))) (.mul 2 (.v 15))) (.mul 2 (.v 13))) (.mul 6 (.v 12))) (.mul 7 (.v 9))) (.mul 6 (.v 0))) (.mul 4 (.v 4))) (.k 1)
private noncomputable def fr1548:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.mul 11 (.v 3)) (.mul 21 (.v 8))) (.mul 20 (.v 10))) (.mul 4 (.v 15))) (.mul 12 (.v 11))) (.mul 4 (.v 13))) (.mul 12 (.v 12))) (.mul 14 (.v 9))) (.mul 12 (.v 0))) (.v 17)) (.mul 12 (.v 16))) (.mul 8 (.v 4))) (.neg (.k 2))
private noncomputable def fr1549:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.v 11) (.mul 4 (.v 16))) (.mul 2 (.v 4)))
private noncomputable def fr1550:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 0)) (.v 18)) (.v 20))
private noncomputable def fr1551:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.add (.sub (.v 11) (.mul 1 (.v 4))) (.v 23)) (.mul 1 (.v 14))) (.v 16)) (.mul 1 (.v 22)))
private noncomputable def fr1552:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.add (.sub (.add (.v 4) (.v 12)) (.mul 2 (.v 23))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 22))) (.v 21))
private noncomputable def fr1553:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.add (.add (.v 4) (.v 12)) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.v 21)) (.mul 4 (.v 20))) (.mul 2 (.v 5)))
private noncomputable def fr1554:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.mul 11 (.v 4)) (.mul 21 (.v 12))) (.mul 20 (.v 14))) (.mul 4 (.v 19))) (.mul 12 (.v 15))) (.mul 4 (.v 17))) (.mul 12 (.v 16))) (.mul 14 (.v 13))) (.mul 12 (.v 0))) (.v 21)) (.mul 12 (.v 20))) (.mul 8 (.v 5)))
private noncomputable def fr1555:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul 6 (.v 9)) (.v 11)) (.mul 6 (.v 4))) (.mul 10 (.v 12))) (.mul 10 (.v 14))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 6 (.v 16))) (.mul 7 (.v 13))) (.mul 6 (.v 0))) (.mul 4 (.v 5)))
private noncomputable def fr1556:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 25))
private noncomputable def fr1557:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.v 12)) (.mul 2 (.v 21))) (.mul 4 (.v 4)))
private noncomputable def fr1558:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.v 13)) (.mul 2 (.v 22))) (.mul 4 (.v 5)))
private noncomputable def fr1559:FQ.R:=.le (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 11)) (.mul 2 (.v 22))) (.mul 2 (.v 14))) (.mul 2 (.v 16))) (.mul 2 (.v 21))) (.v 20)) (.neg (.k 1))
private noncomputable def fr1560:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.add (.sub (.add (.v 3) (.v 10)) (.mul 2 (.v 21))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 20))) (.v 19))
private noncomputable def fr1561:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.v 3)) (.mul 8 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 17))) (.mul 5 (.v 12))) (.mul 2 (.v 4)))
private noncomputable def fr1562:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 8)) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr1563:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 9))
private noncomputable def fr1564:FQ.R:=.le (.add (.sub (.v 14) (.mul 3 (.v 18))) (.v 5)) (.k 1)
private noncomputable def fr1565:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 1))) (.v 5)) (.v 12)) (.v 6)) (.mul 4 (.v 11)))
private noncomputable def fr1566:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 10))) (.v 0))
private noncomputable def fr1567:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 10))) (.v 6)) (.v 5)) (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fr1568:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 10))) (.v 6)) (.v 5)) (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fr1569:FQ.R:=.le (.add (.sub (.v 8) (.mul 1 (.v 11))) (.v 2)) (.k 0)
private noncomputable def fr1570:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.v 10) (.mul 3 (.v 11))) (.v 2))
private noncomputable def fr1571:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 8) (.v 4)) (.mul 1 (.v 9))) (.v 20)) (.mul 1 (.v 10))) (.mul 4 (.v 18)))
private noncomputable def fr1572:FQ.R:=.le (.add (.sub (.v 14) (.mul 1 (.v 20))) (.v 5)) (.k 0)
private noncomputable def fr1573:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.v 21)) (.v 11)) (.mul 4 (.v 19)))
private noncomputable def fr1574:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 19))) (.mul 2 (.v 5)))
private noncomputable def fr1575:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.v 14) (.mul 1 (.v 19))) (.v 5))
private noncomputable def fr1576:FQ.R:=.le (.add (.add (.v 7) (.v 14)) (.v 18)) (.neg (.k 1))
private noncomputable def fr1577:FQ.R:=.le (.add (.sub (.v 13) (.mul 1 (.v 18))) (.v 5)) (.neg (.k 2))
private noncomputable def fr1578:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 8)) (.v 16))
private noncomputable def fr1579:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 8)) (.v 17)) (.v 9)) (.mul 4 (.v 15)))
private noncomputable def fr1580:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr1581:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr1582:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 7)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 0))
private noncomputable def fr1583:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fr1584:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 13))) (.v 9)) (.v 8)) (.v 6)) (.mul 2 (.v 11)))
private noncomputable def fr1585:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 13))) (.v 9)) (.v 8)) (.v 6)) (.mul 2 (.v 11)))
private noncomputable def fr1586:FQ.R:=.le (.sub (.add (.v 1) (.mul 2 (.v 8))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr1587:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.v 11) (.mul 1 (.v 15))) (.v 4))
private noncomputable def fr1588:FQ.R:=.le (.add (.v 11) (.v 18)) (.k 0)
private noncomputable def fr1589:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr1590:FQ.R:=.le (.add (.sub (.v 13) (.mul 1 (.v 18))) (.v 5)) (.neg (.k 1))
private noncomputable def fr1591:FQ.R:=.le (.add (.v 11) (.v 19)) (.k 0)
private noncomputable def fr1592:FQ.R:=.le (.add (.sub (.v 12) (.mul 1 (.v 18))) (.v 5)) (.neg (.k 1))
private noncomputable def fr1593:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr1594:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 14)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.v 9)) (.mul 2 (.v 18))) (.mul 2 (.v 0))) (.v 16))
private noncomputable def fr1595:FQ.R:=.le (.add (.add (.sub (.mul 2 (.v 7)) (.mul 1 (.v 3))) (.v 8)) (.v 16)) (.k 0)
private noncomputable def fr1596:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 6) (.mul 1 (.v 7))) (.mul 2 (.v 11))) (.mul 1 (.v 12))) (.mul 2 (.v 13))) (.v 0)) (.k 0)
private noncomputable def fr1597:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 8))) (.mul 4 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr1598:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 17)) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.v 11)) (.mul 2 (.v 20))) (.mul 2 (.v 1))) (.v 19))
private noncomputable def fr1599:FQ.R:=.le (.sub (.sub (.v 4) (.mul 1 (.v 10))) (.mul 1 (.v 19))) (.neg (.k 1))
private noncomputable def fr1600:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 12))
private noncomputable def fr1601:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 11))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr1602:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 11))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr1603:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1604:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 7) (.v 14))
private noncomputable def fr1605:FQ.R:=.le (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 12)) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.v 8)) (.mul 2 (.v 15))) (.mul 2 (.v 0))) (.v 14)) (.k 2)
private noncomputable def fr1606:FQ.R:=.le (.add (.sub (.v 11) (.mul 3 (.v 13))) (.v 3)) (.neg (.k 1))
private noncomputable def fr1607:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.v 9) (.mul 1 (.v 13))) (.v 3))
private noncomputable def fr1608:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 12))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def fr1609:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 12))) (.v 8)) (.v 7)) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def fr1610:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 16)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1611:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 12) (.mul 3 (.v 14))) (.v 3))
private noncomputable def fr1612:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.sub (.v 10) (.mul 1 (.v 14))) (.v 3))
private noncomputable def fr1613:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 9))) (.mul 4 (.v 13))) (.mul 4 (.v 18))) (.mul 2 (.v 21)))
private noncomputable def fr1614:FQ.R:=.le (.add (.sub (.v 13) (.mul 1 (.v 19))) (.v 5)) (.neg (.k 1))
private noncomputable def fr1615:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 11) (.v 20))
private noncomputable def fr1616:FQ.R:=.le (.sub (.sub (.v 4) (.mul 1 (.v 11))) (.mul 1 (.v 20))) (.neg (.k 1))
private noncomputable def fr1617:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 18)) (.mul 2 (.v 14))) (.mul 4 (.v 15))) (.v 12)) (.mul 2 (.v 21))) (.mul 2 (.v 1))) (.v 20))
private noncomputable def fr1618:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.mul 2 (.v 10)) (.mul 1 (.v 4))) (.v 11)) (.v 20))
private noncomputable def fr1619:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.sub (.v 4) (.mul 1 (.v 11))) (.mul 1 (.v 20)))
private noncomputable def fr1620:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.sub (.v 14) (.mul 1 (.v 20))) (.v 5))
private noncomputable def fr1621:FQ.R:=.le (.add (.sub (.sub (.add (.sub (.v 9) (.mul 1 (.v 10))) (.mul 2 (.v 14))) (.mul 1 (.v 15))) (.mul 2 (.v 16))) (.v 1)) (.k 0)
private noncomputable def fr1622:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 2) (.mul 2 (.v 10))) (.mul 1 (.v 11)))
private noncomputable def fr1623:FQ.R:=.le (.add (.add (.sub (.sub (.v 8) (.mul 1 (.v 20))) (.mul 1 (.v 12))) (.v 1)) (.v 19)) (.neg (.k 1))
private noncomputable def fr1624:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 8))) (.mul 4 (.v 3))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 19))) (.v 11)) (.mul 8 (.v 18)))
private noncomputable def fr1625:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.sub (.v 7) (.mul 1 (.v 19))) (.mul 1 (.v 11))) (.v 1)) (.v 18))
private noncomputable def fr1626:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 19))) (.mul 6 (.v 0))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.neg (.k 3))
private noncomputable def fr1627:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 7))) (.mul 4 (.v 3))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 2 (.v 18))) (.v 10)) (.mul 8 (.v 17)))
private noncomputable def fr1628:FQ.R:=.le (.sub (.add (.add (.sub (.v 8) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1629:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 11))
private noncomputable def fr1630:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 5)) (.v 11)) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr1631:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 0)
private noncomputable def fr1632:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr1633:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 5)) (.v 4)) (.v 2)) (.mul 2 (.v 7)))
private noncomputable def fr1634:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 9))) (.v 5)) (.v 4)) (.v 2)) (.mul 2 (.v 7)))
private noncomputable def fr1635:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def fr1636:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr1637:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.sub (.sub (.v 8) (.mul 1 (.v 20))) (.mul 1 (.v 12))) (.v 1)) (.v 19))
private noncomputable def fr1638:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.add (.sub (.v 10) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 16))) (.mul 1 (.v 1)))
private noncomputable def fr1639:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 0) (.v 6))
private noncomputable def fr1640:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 1) (.v 6))
private noncomputable def fr1641:FQ.R:=.le (.add (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 13))) (.mul 4 (.v 1))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1642:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.add (.sub (.v 9) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.mul 1 (.v 1)))
private noncomputable def fr1643:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 12))) (.mul 4 (.v 1))) (.mul 4 (.v 18)))
private noncomputable def fr1644:FQ.R:=.le (.sub (.add (.mul 4 (.v 19)) (.mul 4 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1645:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.sub (.add (.sub (.mul 8 (.v 7)) (.mul 7 (.v 9))) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 11))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.k 2)
private noncomputable def fr1646:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 16 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 11))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.neg (.k 3))
private noncomputable def fr1647:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 4 (.v 19)) (.mul 4 (.v 11))) (.mul 1 (.v 12)))
private noncomputable def fr1648:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.sub (.add (.sub (.mul 8 (.v 8)) (.mul 7 (.v 10))) (.mul 2 (.v 4))) (.mul 12 (.v 11))) (.mul 6 (.v 14))) (.mul 8 (.v 15))) (.mul 2 (.v 17))) (.mul 10 (.v 16))) (.mul 8 (.v 12))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.k 2)
private noncomputable def fr1649:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.mul 8 (.v 14)) (.v 15)) (.mul 2 (.v 17))) (.mul 4 (.v 16))) (.mul 12 (.v 20))) (.mul 8 (.v 12))) (.mul 2 (.v 13))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 19))) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr1650:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 9)) (.v 3)) (.mul 1 (.v 10))) (.mul 1 (.v 4))) (.mul 6 (.v 11))) (.mul 5 (.v 14))) (.v 17)) (.mul 3 (.v 16))) (.mul 3 (.v 0))) (.mul 4 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 5))) (.v 18)) (.k 3)
private noncomputable def fr1651:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 10)) (.mul 2 (.v 4))) (.mul 12 (.v 11))) (.mul 6 (.v 14))) (.mul 8 (.v 15))) (.mul 2 (.v 17))) (.mul 10 (.v 16))) (.mul 8 (.v 20))) (.mul 6 (.v 0))) (.mul 8 (.v 19))) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.neg (.k 2))
private noncomputable def fr1652:FQ.R:=.le (.sub (.add (.add (.add (.add (.v 7) (.v 10)) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 0))) (.mul 2 (.v 1))) (.neg (.k 1))
private noncomputable def fr1653:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 4 (.v 20)) (.mul 4 (.v 12))) (.mul 1 (.v 13)))
private noncomputable def fr1654:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.v 2) (.mul 3 (.v 8))) (.mul 1 (.v 3))) (.mul 6 (.v 9))) (.mul 3 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 5 (.v 14))) (.mul 4 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.v 16)) (.k 0)
private noncomputable def fr1655:FQ.R:=.le (.add (.add (.add (.add (.sub (.v 8) (.mul 1 (.v 10))) (.mul 3 (.v 0))) (.mul 4 (.v 1))) (.mul 2 (.v 4))) (.v 16)) (.k 0)
private noncomputable def fr1656:FQ.R:=.le (.sub (.sub (.add (.sub (.sub (.v 3) (.mul 1 (.v 9))) (.mul 1 (.v 12))) (.v 14)) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.neg (.k 2))
private noncomputable def fr1657:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.add (.sub (.v 8) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.mul 1 (.v 1)))
private noncomputable def fr1658:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.v 0) (.v 5))
private noncomputable def fr1659:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 11))) (.mul 4 (.v 1))) (.mul 4 (.v 17)))
private noncomputable def fr1660:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr1661:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1662:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 7)) (.mul 2 (.v 4))) (.mul 12 (.v 8))) (.mul 6 (.v 10))) (.mul 16 (.v 11))) (.mul 2 (.v 13))) (.mul 10 (.v 12))) (.mul 8 (.v 9))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 8 (.v 15))) (.mul 4 (.v 5))) (.mul 2 (.v 14)))
private noncomputable def fr1663:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 7) (.mul 1 (.v 4))) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1664:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.mul 5 (.v 4)) (.mul 12 (.v 8))) (.mul 8 (.v 10))) (.v 11)) (.mul 2 (.v 13))) (.mul 4 (.v 12))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 15))) (.mul 4 (.v 5))) (.mul 2 (.v 14))) (.k 6)
private noncomputable def fr1665:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.sub (.add (.sub (.sub (.v 4) (.mul 1 (.v 8))) (.mul 1 (.v 10))) (.v 12)) (.mul 1 (.v 5))) (.mul 1 (.v 6)))
private noncomputable def fr1666:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.v 8)) (.mul 8 (.v 15)))
private noncomputable def fr1667:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1668:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 6)) (.mul 2 (.v 3))) (.mul 12 (.v 7))) (.mul 6 (.v 10))) (.mul 16 (.v 11))) (.mul 2 (.v 13))) (.mul 10 (.v 12))) (.mul 8 (.v 8))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr1669:FQ.R:=.le (.sub (.add (.v 11) (.v 8)) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1670:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.mul 8 (.v 10)) (.v 11)) (.mul 2 (.v 13))) (.mul 4 (.v 12))) (.mul 12 (.v 16))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr1671:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 6)) (.mul 2 (.v 3))) (.mul 12 (.v 7))) (.mul 6 (.v 10))) (.mul 8 (.v 11))) (.mul 2 (.v 13))) (.mul 10 (.v 12))) (.mul 8 (.v 16))) (.mul 6 (.v 0))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.neg (.k 2))
private noncomputable def fr1672:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.add (.add (.sub (.v 6) (.mul 1 (.v 8))) (.mul 3 (.v 0))) (.mul 4 (.v 1))) (.mul 2 (.v 4))) (.v 14))
private noncomputable def fr1673:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 8))) (.mul 1 (.v 9)))
private noncomputable def fr1674:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 16 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 11))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1675:FQ.R:=.le (.sub (.add (.v 14) (.v 11)) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1676:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 19))) (.mul 6 (.v 0))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.neg (.k 2))
private noncomputable def fr1677:FQ.R:=.le (.sub (.add (.mul 4 (.v 19)) (.mul 4 (.v 11))) (.mul 1 (.v 12))) (.k 1)
private noncomputable def fr1678:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.v 2) (.mul 2 (.v 19))) (.mul 1 (.v 11)))
private noncomputable def fr1679:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.mul 8 (.v 13)) (.v 14)) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 12 (.v 19))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr1680:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.mul 5 (.v 4)) (.mul 12 (.v 10))) (.mul 8 (.v 13))) (.v 14)) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.k 6)
private noncomputable def fr1681:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.v 3) (.mul 3 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 3 (.v 13))) (.mul 4 (.v 14))) (.v 16)) (.mul 5 (.v 15))) (.mul 4 (.v 11))) (.mul 1 (.v 12))) (.mul 3 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 17)) (.k 0)
private noncomputable def fr1682:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 9) (.mul 1 (.v 4))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1683:FQ.R:=.le (.add (.k 1) (.k 1)) (.sub (.add (.mul 4 (.v 19)) (.mul 4 (.v 11))) (.mul 1 (.v 12)))
private noncomputable def fr1684:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 19))) (.mul 6 (.v 0))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1685:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 8)) (.v 3)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 6 (.v 10))) (.mul 5 (.v 13))) (.v 16)) (.mul 3 (.v 15))) (.mul 3 (.v 0))) (.mul 4 (.v 1))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.v 17)) (.k 3)
private noncomputable def fr1686:FQ.R:=.le (.add (.k 6) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.mul 5 (.v 4)) (.mul 12 (.v 10))) (.mul 8 (.v 13))) (.v 14)) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1687:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 9)) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 19))) (.mul 6 (.v 0))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1688:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.mul 7 (.v 8)) (.mul 2 (.v 4))) (.mul 12 (.v 9))) (.mul 6 (.v 12))) (.mul 16 (.v 13))) (.mul 2 (.v 15))) (.mul 10 (.v 14))) (.mul 8 (.v 10))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 8 (.v 17))) (.mul 4 (.v 5))) (.mul 2 (.v 16)))
private noncomputable def fr1689:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.v 3) (.mul 3 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 3 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 5 (.v 14))) (.mul 4 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 16)) (.k 0)
private noncomputable def fr1690:FQ.R:=.le (.sub (.add (.add (.sub (.sub (.v 8) (.mul 1 (.v 4))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1691:FQ.R:=.le (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.mul 8 (.v 12)) (.v 13)) (.mul 2 (.v 15))) (.mul 4 (.v 14))) (.mul 12 (.v 18))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 17))) (.mul 4 (.v 5))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr1692:FQ.R:=.le (.add (.k 3) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.sub (.add (.mul 4 (.v 7)) (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 5 (.v 12))) (.v 15)) (.mul 3 (.v 14))) (.mul 3 (.v 0))) (.mul 4 (.v 1))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr1693:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.mul 4 (.v 18)) (.mul 4 (.v 10))) (.mul 1 (.v 11)))
private noncomputable def fr1694:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.add (.sub (.v 7) (.mul 1 (.v 11))) (.v 1)) (.v 18))
private noncomputable def fr1695:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.add (.add (.mul 8 (.v 13)) (.v 14)) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 12 (.v 19))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.mul 6 (.v 0))) (.mul 7 (.v 1))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1696:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.mul 1 (.v 1))) (.k 0)
private noncomputable def fr1697:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.sub (.v 9) (.mul 1 (.v 4))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.mul 1 (.v 1)))
private noncomputable def fr1698:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.v 14) (.v 11)) (.mul 1 (.v 1)))
private noncomputable def fr1699:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.v 3) (.mul 3 (.v 8))) (.mul 1 (.v 4))) (.mul 6 (.v 9))) (.mul 3 (.v 12))) (.mul 4 (.v 13))) (.v 15)) (.mul 5 (.v 14))) (.mul 4 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr1700:FQ.R:=.le (.add (.k 2) (.k 1)) (.sub (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.sub (.add (.sub (.mul 8 (.v 7)) (.mul 7 (.v 9))) (.mul 2 (.v 4))) (.mul 12 (.v 10))) (.mul 6 (.v 13))) (.mul 8 (.v 14))) (.mul 2 (.v 16))) (.mul 10 (.v 15))) (.mul 8 (.v 11))) (.mul 6 (.v 0))) (.mul 8 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr1701:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 16))) (.mul 1 (.v 1)))
private noncomputable def fr1702:FQ.R:=.le (.sub (.add (.sub (.add (.add (.add (.sub (.mul 2 (.v 10)) (.mul 4 (.v 19))) (.mul 2 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 21))) (.mul 1 (.v 12))) (.mul 2 (.v 22))) (.mul 2 (.v 1))) (.neg (.k 1))
private noncomputable def fr1703:FQ.R:=.le (.sub (.add (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 2 (.v 11))) (.mul 4 (.v 19))) (.mul 2 (.v 15))) (.mul 4 (.v 16))) (.mul 1 (.v 12))) (.mul 2 (.v 22))) (.mul 2 (.v 1))) (.neg (.k 2))
private noncomputable def fr1704:FQ.R:=.le (.add (.sub (.add (.add (.sub (.mul 4 (.v 19)) (.mul 4 (.v 16))) (.mul 2 (.v 21))) (.v 12)) (.mul 2 (.v 22))) (.mul 4 (.v 5))) (.k 1)
private noncomputable def fr1705:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.add (.add (.sub (.mul 4 (.v 19)) (.mul 4 (.v 16))) (.mul 2 (.v 21))) (.v 12)) (.mul 2 (.v 22))) (.mul 4 (.v 5)))
private noncomputable def fr1706:FQ.R:=.le (.sub (.mul 4 (.v 2)) (.mul 1 (.v 13))) (.neg (.k 1))
private noncomputable def fr1707:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 2 (.v 10)) (.mul 4 (.v 19))) (.mul 2 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 21))) (.mul 1 (.v 12))) (.mul 2 (.v 22))) (.mul 2 (.v 1)))
private noncomputable def fr1708:FQ.R:=.le (.add (.add (.sub (.add (.mul 3 (.v 8)) (.v 12)) (.mul 1 (.v 13))) (.mul 3 (.v 1))) (.mul 3 (.v 20))) (.k 0)
private noncomputable def fr1709:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.add (.sub (.add (.mul 3 (.v 8)) (.v 12)) (.mul 1 (.v 13))) (.mul 3 (.v 1))) (.mul 3 (.v 20)))
private noncomputable def fr1710:FQ.R:=.le (.add (.neg (.k 2)) (.k 1)) (.sub (.add (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 2 (.v 11))) (.mul 4 (.v 19))) (.mul 2 (.v 15))) (.mul 4 (.v 16))) (.mul 1 (.v 12))) (.mul 2 (.v 22))) (.mul 2 (.v 1)))
private noncomputable def fr1711:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 12)) (.v 24)) (.v 13)) (.mul 4 (.v 20)))
private noncomputable def fr1712:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 15))) (.mul 2 (.v 24))) (.v 13)) (.mul 8 (.v 20)))
private noncomputable def fr1713:FQ.R:=.le (.sub (.add (.v 15) (.v 12)) (.mul 1 (.v 1))) (.neg (.k 1))
private noncomputable def fr1714:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 9)) (.v 17)) (.v 10)) (.mul 4 (.v 15)))
private noncomputable def fr1715:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 6)))
private noncomputable def fr1716:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.v 10)) (.mul 2 (.v 16))) (.mul 4 (.v 5)))
private noncomputable def fr1717:FQ.R:=.le (.add (.sub (.v 12) (.mul 1 (.v 15))) (.v 5)) (.k 2)
private noncomputable def fr1718:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.sub (.v 13) (.mul 1 (.v 18))) (.v 5))
private noncomputable def fr1719:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr1720:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 11)) (.v 20)) (.v 12)) (.mul 4 (.v 18)))
private noncomputable def fr1721:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 9))) (.mul 4 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr1722:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.sub (.add (.v 14) (.v 12)) (.mul 1 (.v 1)))
private noncomputable def fr1723:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 3))) (.v 8)) (.v 15)) (.v 9)) (.mul 4 (.v 14)))
private noncomputable def fr1724:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 14))) (.mul 2 (.v 5)))
private noncomputable def fr1725:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 4))
private noncomputable def fr1726:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 3))
private noncomputable def fr1727:FQ.R:=.le (.add (.sub (.v 6) (.mul 1 (.v 8))) (.v 1)) (.k 1)
private noncomputable def fr1728:FQ.R:=.le (.add (.sub (.v 7) (.mul 3 (.v 8))) (.v 1)) (.k 2)
private noncomputable def fr1729:FQ.R:=.le (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 0))) (.mul 1 (.v 4))) (.v 10)) (.mul 1 (.v 5))) (.mul 4 (.v 8))) (.k 0)
private noncomputable def fr1730:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 7))
private noncomputable def fr1731:FQ.R:=.le (.add (.sub (.v 11) (.mul 1 (.v 14))) (.v 4)) (.k 1)
private noncomputable def fr1732:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.sub (.v 13) (.mul 3 (.v 14))) (.v 4))
private noncomputable def fr1733:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.v 13) (.mul 1 (.v 18))) (.v 5))
private noncomputable def fr1734:FQ.R:=.le (.add (.sub (.v 14) (.mul 3 (.v 17))) (.v 4)) (.k 5)
private noncomputable def fr1735:FQ.R:=.le (.add (.k 5) (.k 1)) (.add (.sub (.v 16) (.mul 3 (.v 19))) (.v 5))
private noncomputable def fr1736:FQ.R:=.le (.add (.sub (.v 14) (.mul 3 (.v 17))) (.v 4)) (.k 2)
private noncomputable def fr1737:FQ.R:=.le (.add (.k 2) (.k 1)) (.add (.sub (.v 16) (.mul 3 (.v 19))) (.v 5))
private noncomputable def fr1738:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.mul 4 (.v 9))) (.mul 2 (.v 3)))
private noncomputable def fr1739:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.k 2) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 4 (.v 8))) (.v 7)) (.mul 2 (.v 10))) (.mul 4 (.v 2)))
private noncomputable def fr1740:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 5))
private noncomputable def fr1741:FQ.R:=.le (.add (.sub (.v 8) (.mul 1 (.v 9))) (.v 2)) (.k 1)
private noncomputable def fr1742:FQ.R:=.le (.sub (.v 0) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr1743:FQ.R:=.le (.add (.k 1) (.k 1)) (.add (.sub (.v 14) (.mul 1 (.v 19))) (.v 5))
private noncomputable def fr1744:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 20)
private noncomputable def fr1745:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.mul 1 (.v 11))) (.v 21)) (.mul 1 (.v 12))) (.mul 4 (.v 19)))
private noncomputable def fr1746:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr1747:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 23))) (.v 12)) (.mul 8 (.v 19)))
private noncomputable def fr1748:FQ.R:=.le (.sub (.v 11) (.mul 1 (.v 23))) (.neg (.k 1))
private noncomputable def fr1749:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 4 (.v 8))) (.mul 1 (.v 2))) (.v 9)) (.v 3)) (.mul 6 (.v 10))) (.mul 5 (.v 12))) (.mul 1 (.v 15))) (.mul 3 (.v 14))) (.mul 4 (.v 11))) (.mul 3 (.v 0))) (.mul 2 (.v 4))) (.mul 1 (.v 16))) (.k 1)
private noncomputable def fr1750:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.mul 5 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 3))) (.mul 8 (.v 10))) (.mul 4 (.v 5))) (.mul 8 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 4 (.v 14))) (.mul 5 (.v 11))) (.mul 4 (.v 0))) (.mul 4 (.v 17))) (.mul 2 (.v 4))) (.neg (.k 1))
private noncomputable def fr1751:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.v 7) (.v 13)) (.v 17))
private noncomputable def fr1752:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.add (.add (.add (.add (.sub (.add (.add (.add (.sub (.add (.sub (.sub (.mul 5 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 3))) (.mul 8 (.v 10))) (.mul 4 (.v 6))) (.mul 8 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 16))) (.mul 4 (.v 15))) (.mul 5 (.v 11))) (.mul 4 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr1753:FQ.R:=.le (.v 14) (.neg (.k 3))
private noncomputable def fr1754:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 7)) (.v 16))
private noncomputable def fr1755:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 6)) (.v 18)) (.v 10)) (.v 12)) (.v 17))
private noncomputable def fr1756:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 19))
private noncomputable def fr1757:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 19)) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr1758:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 11)) (.v 15))
private noncomputable def fr1759:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 1))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 2 (.v 19))) (.v 8)) (.mul 8 (.v 15)))
private noncomputable def fr1760:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mul 4 (.v 4)) (.mul 4 (.v 5))) (.mul 1 (.v 1))) (.v 6)) (.v 2)) (.mul 6 (.v 7))) (.mul 5 (.v 10))) (.mul 1 (.v 13))) (.mul 3 (.v 12))) (.mul 4 (.v 8))) (.mul 3 (.v 0))) (.mul 2 (.v 3))) (.mul 1 (.v 14)))
private noncomputable def fr1761:FQ.R:=.le (.v 11) (.neg (.k 3))
private noncomputable def fr1762:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 14)
private noncomputable def fr1763:FQ.R:=.le (.add (.k 0) (.k 1)) (.add (.sub (.add (.sub (.sub (.v 9) (.mul 1 (.v 10))) (.mul 1 (.v 22))) (.v 14)) (.mul 1 (.v 16))) (.v 21))
private noncomputable def fr1764:FQ.R:=.le (.add (.k 0) (.k 1)) (.sub (.v 0) (.mul 1 (.v 21)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,21,76,60,4,56,4,18,4,20,96,39,80,9,88,18,27,40,2,18]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr156,fr44,fr67,fr89,fr63,fr157,fr158,fr159,fr160,fr161,fr93,fr162,fr163,fr164,fr165,fr166,fr74],[4,4,4,32,4,6,4,8,2,7,12,4,28,1,4,4,10]⟩,⟨[fr251,fr238,fr89,fr69,fr172,fr173,fr252,fr253,fr98,fr100,fr63,fr254,fr178,fr255,fr256,fr257,fr258,fr259,fr207,fr222],[21,192,96,216,51,51,42,216,42,192,324,12,78,32,60,60,126,13,36,180]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr134,fr135,fr26,fr126],[24,123,820,22,404,24,148,404,39,48,124,21,324,12,112,296,6,24,428,246]⟩,⟨[fr90,fr321,fr239,fr209,fr322,fr323,fr324,fr325,fr326,fr212,fr327,fr201,fr63,fr244,fr328,fr329,fr330,fr331,fr332,fr333,fr207],[34,17,8,8,4,32,16,11,68,15,8,12,8,4,34,34,4,12,8,104,50]⟩,⟨[fr0,fr52,fr123,fr356,fr17,fr32,fr33,fr34,fr35,fr110,fr357,fr39,fr41,fr42,fr149,fr44,fr45,fr47,fr26,fr126],[16,52,7,13,68,12,16,12,4,32,8,22,12,12,8,8,4,8,30,32]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr49,fr382,fr17,fr383,fr89,fr69,fr384,fr385,fr159,fr52,fr386,fr387,fr161,fr63,fr388,fr389,fr390,fr165,fr74],[144,144,144,32,480,32,83,32,120,168,56,9,48,208,32,42,72,256,176]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,21,76,60,4,56,4,18,4,20,96,39,80,9,88,18,27,40,2,18]⟩,⟨[fr417,fr53,fr120,fr54,fr68,fr56,fr17,fr32,fr34,fr80,fr110,fr59,fr82,fr42,fr86,fr44,fr45,fr427,fr111,fr84,fr121],[9016,257,5633,15588,654,11600,33440,2508,2508,3204,10908,14800,1164,1164,148,6408,1672,4508,876,2328,8424]⟩,⟨[fr0,fr417,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr90,fr132,fr16,fr44,fr134,fr301,fr135,fr26,fr126],[18,14,87,538,13,254,18,97,254,24,36,79,222,9,63,194,8,7,18,286,174]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,21,76,60,4,56,4,18,4,20,96,39,80,9,88,18,27,40,2,18]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr134,fr135,fr26,fr126],[24,123,820,22,404,24,148,404,39,48,124,21,324,12,112,296,6,24,428,246]⟩,⟨[fr481,fr89,fr90,fr91,fr44,fr482,fr172,fr173,fr252,fr175,fr483,fr98,fr484,fr100,fr372,fr63,fr328,fr329,fr254,fr165,fr207],[36,874,212,31,144,70,68,68,156,288,280,125,140,136,140,312,140,140,16,178,327]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr0,fr138,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18],[74,6,40,184,80,100,17,74,17,43,148,66,145,34,142,37,9,86,37,0,6]⟩,⟨[fr0,fr138,fr123,fr2,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18,fr26,fr126],[32,8,5,112,6,32,6,24,64,38,35,12,31,16,12,48,16,0,8,50,10]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr506,fr507,fr135,fr26,fr126],[24,129,908,26,460,24,164,460,51,48,140,39,348,12,128,328,12,0,24,460,258]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr48,fr49,fr529,fr17,fr51,fr52,fr530,fr54,fr56,fr63,fr349,fr58,fr59,fr531,fr352,fr93,fr74,fr121],[1,4,4,4,1,19,6,8,13,24,2,8,15,2,2,4,4,12]⟩,⟨[fr440,fr535,fr358,fr89,fr91,fr44,fr172,fr173,fr536,fr175,fr537,fr98,fr538,fr100,fr327,fr69,fr539,fr540,fr328,fr207,fr222],[132,2,51,352,16,216,56,56,64,224,1,56,64,45,94,128,66,0,66,116,102]⟩,⟨[fr0,fr138,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18],[74,6,40,184,80,100,17,74,17,43,148,66,145,34,142,37,9,86,37,0,6]⟩,⟨[fr0,fr138,fr123,fr2,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18,fr26,fr126],[32,8,5,112,6,32,6,24,64,38,35,12,31,16,12,48,16,0,8,50,10]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr506,fr507,fr135,fr26,fr126],[24,129,908,26,460,24,164,460,51,48,140,39,348,12,128,328,12,0,24,460,258]⟩,⟨[fr0,fr138,fr123,fr2,fr6,fr7,fr8,fr9,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18,fr186,fr26,fr126],[32,8,5,112,6,32,6,24,38,35,12,31,16,12,48,16,0,8,64,50,10]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr48,fr49,fr529,fr17,fr51,fr52,fr530,fr54,fr56,fr63,fr349,fr58,fr59,fr531,fr352,fr93,fr74,fr121],[1,4,4,4,1,19,6,8,13,24,2,8,15,2,2,4,4,12]⟩]
private theorem frk0:FQ.allOk 20 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr25,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,15,16,82,24,89,16,8,64,8,8]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr27,fr6,fr7,fr8,fr9,fr28,fr29,fr11,fr12,fr13,fr14,fr15,fr30,fr17,fr25,fr31,fr19],[20,21,24,54,28,84,26,20,26,18,84,12,16,47,6,93,16,6,36,2,8,12]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr223,fr54,fr44,fr224,fr59,fr61,fr225,fr226,fr152,fr227,fr228,fr229,fr230,fr231,fr232,fr233,fr234,fr235,fr167,fr236,fr168,fr121],[594,1056,132,132,198,231,33,132,6006,462,165,264,16,132,72,132,264,1815,66,297,1012,660]⟩,⟨[fr237,fr20,fr238,fr208,fr79,fr69,fr239,fr209,fr240,fr241,fr242,fr243,fr63,fr244,fr187,fr245,fr246,fr247,fr248,fr249,fr250,fr74],[20,20,11,129,12,48,12,12,6,48,9,10,12,8,8,8,56,24,48,3,12,12]⟩,⟨[fr284,fr0,fr237,fr20,fr238,fr79,fr69,fr239,fr285,fr209,fr241,fr63,fr244,fr286,fr287,fr249,fr288,fr250,fr74,fr121],[6,24,12,12,39,12,48,18,24,18,48,12,6,2,12,18,13,12,12,60]⟩,⟨[fr0,fr52,fr367,fr123,fr344,fr20,fr368,fr32,fr33,fr34,fr35,fr58,fr38,fr39,fr40,fr42,fr149,fr44,fr45,fr301,fr369,fr26,fr126],[48,204,16,29,31,124,4,12,48,12,8,64,16,74,12,24,8,16,12,8,8,98,112]⟩,⟨[fr0,fr52,fr367,fr123,fr344,fr20,fr368,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr369,fr26,fr126],[144,548,48,55,105,452,32,84,144,84,24,192,80,128,158,72,64,48,56,64,64,270,256]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr176,fr242,fr161,fr69,fr376,fr377,fr378,fr74],[33,132,132,132,33,4,288,264,65,65,48,264,40,62,336,32,6,140,4,44,64,136]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr69,fr377,fr380,fr381,fr74],[15,30,30,30,15,60,60,15,15,10,60,15,15,16,30,10,1,15,30]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr89,fr44,fr172,fr173,fr174,fr175,fr379,fr242,fr69,fr163,fr377,fr380,fr291,fr74],[15,60,60,60,15,120,180,45,45,20,180,32,30,60,30,20,2,60,60]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr177,fr161,fr69,fr376,fr394],[33,132,132,132,33,4,288,264,65,65,70,264,40,62,64,192,32,66,6,140,4,136]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr177,fr161,fr376,fr395,fr74],[33,132,132,132,33,4,288,264,65,65,70,264,40,62,64,192,32,66,6,4,140,136]⟩,⟨[fr289,fr65,fr170,fr67,fr375,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr177,fr161,fr69,fr376,fr396,fr74],[33,132,132,33,4,288,264,65,65,70,264,40,62,64,192,32,66,6,140,4,132,136]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr89,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr177,fr161,fr69,fr376,fr397,fr74],[33,132,132,132,33,4,288,65,65,70,264,40,62,64,192,32,66,6,140,4,264,136]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr177,fr161,fr69,fr376,fr398,fr74],[33,132,132,132,33,4,264,65,65,70,264,40,62,64,192,32,66,6,140,4,288,136]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr375,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr52,fr379,fr176,fr242,fr161,fr69,fr376,fr399,fr74],[33,132,132,132,33,4,288,264,65,65,48,264,40,62,64,16,32,6,140,4,44,136]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr25,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,15,16,82,24,89,16,8,64,8,8]⟩,⟨[fr0,fr400,fr1,fr401,fr3,fr20,fr32,fr33,fr34,fr35,fr36,fr402,fr38,fr39,fr40,fr147,fr41,fr43,fr44,fr45,fr403,fr47],[16,4,14,7,50,12,18,16,18,12,56,2,24,4,37,4,33,12,32,2,8,8]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr25,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,15,16,82,24,89,16,8,64,8,8]⟩,⟨[fr429,fr0,fr417,fr85,fr123,fr2,fr4,fr430,fr128,fr129,fr10,fr11,fr12,fr14,fr132,fr431,fr16,fr44,fr432,fr135,fr47,fr26,fr126],[6,24,32,6,17,222,5,14,24,80,222,165,123,123,40,28,16,160,28,24,56,103,6]⟩,⟨[fr417,fr346,fr54,fr20,fr32,fr433,fr34,fr80,fr36,fr59,fr242,fr17,fr42,fr86,fr44,fr45,fr427,fr434,fr111,fr152,fr84,fr74],[20,3,96,24,3,3,3,18,24,27,3,12,6,8,36,2,4,6,12,93,12,14]⟩,⟨[fr417,fr346,fr54,fr68,fr20,fr32,fr433,fr34,fr80,fr36,fr59,fr61,fr242,fr17,fr42,fr44,fr45,fr427,fr434,fr307,fr84,fr74,fr121],[24,20,12,2,28,7,2,7,4,28,3,2,43,8,4,8,4,8,4,31,8,34,36]⟩,⟨[fr0,fr417,fr435,fr20,fr123,fr79,fr2,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr436,fr26,fr126],[8,12,12,12,16,12,64,8,14,32,20,15,32,10,14,28,5,8,12,56,32]⟩,⟨[fr440,fr392,fr20,fr79,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr242,fr177,fr69,fr441,fr427,fr376,fr442,fr163,fr443,fr74],[8,2,2,2,16,4,3,3,3,4,1,3,1,6,2,3,2,10,23,2,1]⟩,⟨[fr65,fr417,fr428,fr27,fr367,fr346,fr54,fr17,fr32,fr34,fr80,fr110,fr82,fr61,fr242,fr42,fr44,fr45,fr427,fr111,fr168,fr74,fr121],[24,36,24,24,4,21,72,76,18,18,16,76,10,9,60,12,32,9,6,4,28,64,42]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr25,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,15,16,82,24,89,16,8,64,8,8]⟩,⟨[fr0,fr454,fr367,fr1,fr3,fr5,fr20,fr32,fr33,fr34,fr35,fr36,fr402,fr38,fr39,fr40,fr41,fr43,fr44,fr45,fr301,fr403,fr47],[128,2,24,65,158,56,248,98,128,98,28,264,1,56,34,183,93,28,108,25,2,52,28]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr0,fr79,fr54,fr17,fr32,fr34,fr35,fr110,fr39,fr42,fr44,fr150,fr152,fr333,fr168,fr463,fr403,fr473,fr476,fr477],[4,4,16,14,4,4,3,14,6,1,8,2,14,4,2,12,2,8,4,4]⟩,⟨[fr0,fr52,fr367,fr123,fr344,fr20,fr368,fr32,fr33,fr34,fr35,fr58,fr38,fr39,fr40,fr42,fr149,fr44,fr45,fr301,fr369,fr26,fr126],[48,204,16,29,31,124,4,12,48,12,8,64,16,74,12,24,8,16,12,8,8,98,112]⟩,⟨[fr0,fr52,fr367,fr123,fr344,fr20,fr368,fr32,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr369,fr26,fr126],[48,116,16,15,25,164,4,28,48,28,8,64,16,46,20,24,8,16,12,8,8,70,72]⟩]
private theorem frk1:FQ.allOk 22 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr3,fr5,fr20,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46,fr47],[20,9,24,4,24,14,20,14,9,36,6,12,4,26,39,13,6,18,5,4,6]⟩,⟨[fr48,fr50,fr17,fr51,fr52,fr53,fr85,fr54,fr55,fr68,fr56,fr57,fr58,fr59,fr40,fr61,fr62,fr86,fr63,fr87],[2,8,8,2,4,5,8,12,10,2,12,4,28,8,25,25,4,12,8,8]⟩,⟨[fr67,fr44,fr172,fr173,fr174,fr175,fr176,fr177,fr163,fr178,fr271,fr272,fr273,fr274,fr275,fr180,fr276,fr74,fr121],[1174,2608,944,652,236,2608,1888,236,472,472,118,472,472,144,292,115,587,932,4088]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr64,fr67,fr52,fr346,fr347,fr54,fr68,fr63,fr44,fr348,fr349,fr350,fr351,fr59,fr69,fr352,fr353,fr93,fr354,fr355,fr74,fr121],[60,60,420,99,129,96,16,240,388,60,40,240,64,262,224,32,8,80,120,64,46,512]⟩,⟨[fr289,fr67,fr171,fr358,fr359,fr89,fr91,fr63,fr44,fr360,fr361,fr158,fr362,fr98,fr52,fr363,fr364,fr93,fr365,fr366,fr207,fr222],[28,28,388,59,121,352,16,336,292,28,120,336,96,278,72,64,56,240,24,56,142,416]⟩,⟨[fr391,fr392,fr20,fr89,fr44,fr172,fr173,fr174,fr175,fr52,fr379,fr242,fr69,fr393,fr377,fr380,fr390,fr74],[30,30,30,60,60,15,15,10,60,15,16,15,30,15,10,1,15,30]⟩,⟨[fr391,fr412,fr415,fr20,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr414],[16,16,16,16,17,76,34,2,4,76,24,76,15,16,58,16,61,8,8,48,4]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr449,fr391,fr450,fr20,fr238,fr383,fr346,fr54,fr69,fr451,fr70,fr59,fr60,fr242,fr452,fr63,fr427,fr453,fr278,fr74,fr121],[54,102,102,102,54,38,96,432,38,89,38,162,32,138,51,178,57,38,166,275,192]⟩,⟨[fr48,fr50,fr17,fr51,fr52,fr53,fr85,fr54,fr55,fr68,fr56,fr57,fr58,fr59,fr40,fr61,fr62,fr86,fr63,fr87],[2,8,8,2,4,5,8,12,10,2,12,4,28,8,25,25,4,12,8,8]⟩,⟨[fr0,fr138,fr457,fr2,fr3,fr6,fr7,fr8,fr9,fr277,fr11,fr13,fr14,fr90,fr15,fr16,fr17,fr18,fr142,fr19,fr26],[8,4,8,104,24,7,8,7,20,32,11,2,14,15,8,18,40,12,113,8,28]⟩,⟨[fr0,fr367,fr123,fr20,fr32,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr43,fr149,fr44,fr45,fr307,fr47,fr26,fr126],[30,6,27,50,20,30,20,7,50,2,22,68,18,1,5,14,6,70,6,79,48]⟩,⟨[fr458,fr459,fr17,fr51,fr85,fr89,fr63,fr157,fr158,fr159,fr160,fr161,fr93,fr162,fr163,fr168,fr165,fr460,fr74],[1,4,4,1,4,32,4,6,4,8,2,6,12,4,29,1,4,4,8]⟩,⟨[fr0,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr90,fr42,fr149,fr44,fr45,fr150,fr152,fr403,fr473,fr474,fr475,fr26],[56,352,104,29,32,35,66,104,63,29,22,44,280,14,44,371,4,48,6,48,48]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr251,fr495,fr238,fr171,fr496,fr358,fr370,fr89,fr91,fr93,fr69,fr497,fr94,fr95,fr498,fr98,fr52,fr101,fr102,fr366,fr207,fr222],[8,18,8,184,16,24,55,36,6,120,76,17,42,120,9,126,27,34,84,34,28,192]⟩,⟨[fr449,fr391,fr450,fr20,fr238,fr383,fr346,fr54,fr69,fr451,fr70,fr59,fr60,fr242,fr452,fr63,fr427,fr453,fr278,fr74,fr121],[54,102,102,102,54,38,96,432,38,89,38,162,32,138,51,178,57,38,166,275,192]⟩,⟨[fr103,fr0,fr85,fr367,fr123,fr17,fr32,fr33,fr34,fr35,fr110,fr512,fr41,fr90,fr42,fr44,fr513,fr514,fr301,fr307,fr26,fr126],[1,12,1,4,6,16,7,12,7,2,16,2,10,16,6,4,6,0,2,16,18,12]⟩,⟨[fr0,fr138,fr123,fr2,fr6,fr7,fr8,fr9,fr277,fr22,fr11,fr14,fr90,fr15,fr16,fr17,fr504,fr505,fr18,fr515,fr26,fr126],[250,106,91,272,143,250,143,87,356,36,50,197,272,125,87,174,125,0,34,356,394,182]⟩,⟨[fr0,fr138,fr123,fr20,fr6,fr7,fr8,fr9,fr277,fr22,fr11,fr14,fr90,fr15,fr16,fr17,fr504,fr505,fr18,fr291,fr26,fr126],[250,106,91,356,143,250,143,87,356,36,50,197,272,125,87,174,125,0,34,272,394,182]⟩,⟨[fr0,fr40,fr516,fr2,fr5,fr6,fr7,fr8,fr9,fr10,fr517,fr11,fr12,fr13,fr15,fr16,fr17,fr504,fr505,fr26,fr126],[4,25,6,8,7,1,4,1,2,8,12,9,6,2,2,6,4,8,0,4,12]⟩,⟨[fr0,fr40,fr516,fr2,fr5,fr6,fr7,fr8,fr9,fr277,fr517,fr11,fr12,fr13,fr15,fr16,fr17,fr504,fr505,fr26,fr126],[4,21,6,8,3,3,4,3,2,8,16,5,4,2,2,8,4,10,0,4,12]⟩,⟨[fr0,fr138,fr123,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr90,fr15,fr16,fr17,fr504,fr505,fr18,fr541,fr333,fr542,fr26,fr126],[8,8,56,64,80,20,8,20,19,80,128,25,12,24,4,0,8,14,64,92,128,112]⟩,⟨[fr0,fr457,fr2,fr3,fr20,fr6,fr7,fr8,fr9,fr277,fr13,fr14,fr90,fr15,fr17,fr504,fr505,fr543,fr26],[8,1,16,2,12,6,8,6,4,16,4,13,4,4,8,4,0,5,8]⟩,⟨[fr0,fr138,fr123,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr12,fr13,fr90,fr16,fr17,fr504,fr505,fr18,fr342,fr26,fr126],[270,14,24,624,540,199,270,199,104,540,92,97,128,112,21,298,135,0,14,90,332,48]⟩,⟨[fr0,fr40,fr516,fr2,fr5,fr20,fr6,fr7,fr8,fr9,fr10,fr11,fr13,fr15,fr17,fr504,fr505,fr26,fr126],[4,19,6,8,13,24,1,4,1,2,8,15,2,2,4,2,0,4,12]⟩,⟨[fr0,fr544,fr52,fr367,fr356,fr5,fr17,fr32,fr33,fr34,fr35,fr110,fr545,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr301,fr26,fr126],[12,4,37,4,14,19,40,7,12,7,2,16,2,23,2,6,6,4,6,0,4,4,28]⟩,⟨[fr449,fr391,fr450,fr20,fr238,fr383,fr346,fr54,fr69,fr451,fr70,fr59,fr60,fr242,fr452,fr86,fr63,fr453,fr278,fr74,fr121],[24,96,96,96,24,38,87,420,38,86,38,129,29,150,48,57,172,38,154,308,174]⟩,⟨[fr0,fr553,fr1,fr2,fr3,fr4,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,4,21,76,60,4,60,4,18,4,20,96,43,72,9,88,18,27,40,2,18]⟩,⟨[fr391,fr412,fr415,fr20,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr414],[16,16,16,16,17,76,34,2,4,76,24,76,15,16,58,16,61,8,8,48,4]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩]
private theorem frk2:FQ.allOk 21 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr75,fr76,fr77,fr78,fr79,fr53,fr54,fr55,fr56,fr20,fr32,fr34,fr80,fr36,fr81,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr45,fr84],[10,40,40,40,10,26,56,58,24,68,26,26,29,104,18,24,16,61,14,104,23,12,58,3,6]⟩,⟨[fr103,fr105,fr107,fr85,fr53,fr108,fr120,fr54,fr68,fr56,fr17,fr32,fr34,fr80,fr110,fr59,fr61,fr42,fr86,fr44,fr111,fr112,fr121],[77,308,308,77,200,308,406,592,72,1032,2672,257,257,174,1048,888,514,154,462,348,20,308,412]⟩,⟨[fr136,fr0,fr137,fr138,fr139,fr2,fr3,fr6,fr140,fr7,fr8,fr9,fr28,fr11,fr14,fr90,fr15,fr30,fr16,fr17,fr141,fr18,fr142,fr19,fr26],[2,32,2,24,32,416,92,27,2,32,27,84,128,55,54,61,32,4,72,168,4,52,483,32,108]⟩,⟨[fr136,fr0,fr137,fr123,fr2,fr4,fr27,fr6,fr140,fr7,fr8,fr9,fr28,fr11,fr14,fr90,fr15,fr30,fr17,fr141,fr143,fr19,fr26,fr126],[4,16,4,18,12,2,76,23,4,16,23,16,76,19,46,47,16,8,32,8,35,16,54,28]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr123,fr108,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr147,fr41,fr42,fr44,fr45,fr148,fr112,fr26,fr126],[13,4,2,2,13,5,2,8,3,4,3,1,8,12,24,3,3,2,1,50,2,14,10]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr108,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr150,fr151,fr152,fr153,fr112],[11,8,24,24,11,24,160,56,11,8,11,32,56,44,16,16,46,64,2,20,76,160,24,24]⟩,⟨[fr103,fr0,fr107,fr85,fr108,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr150,fr152,fr154,fr155,fr112,fr26],[17,16,48,22,48,320,112,22,16,22,64,112,131,32,32,54,128,4,40,320,5,48,48,76]⟩,⟨[fr103,fr105,fr107,fr108,fr54,fr55,fr17,fr32,fr34,fr80,fr110,fr59,fr42,fr86,fr44,fr111,fr152,fr167,fr168,fr169,fr112],[5,8,8,8,64,20,28,5,5,12,28,16,4,4,24,8,76,2,12,5,8]⟩,⟨[fr103,fr105,fr107,fr85,fr108,fr54,fr17,fr32,fr34,fr80,fr110,fr59,fr42,fr86,fr45,fr111,fr152,fr194,fr195,fr196,fr197,fr112,fr74,fr121],[27,80,80,36,56,256,64,8,8,48,64,59,16,34,6,32,280,12,1,24,8,56,36,4]⟩,⟨[fr122,fr0,fr79,fr108,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr18,fr278,fr279,fr280,fr281,fr282,fr283,fr26,fr126],[21,60,102,60,96,216,66,60,66,42,216,87,192,60,84,12,18,22,60,51,8,60,36,120]⟩,⟨[fr0,fr107,fr123,fr108,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr44,fr45,fr151,fr297,fr298,fr299,fr300,fr112,fr26,fr126],[4,2,5,2,8,3,4,3,1,8,1,3,3,2,1,2,1,13,26,14,2,14,10]⟩,⟨[fr103,fr0,fr105,fr107,fr108,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr90,fr42,fr44,fr45,fr301,fr150,fr152,fr302,fr112,fr26],[22,8,24,24,24,160,56,11,8,11,32,56,55,16,11,16,64,2,76,20,149,22,24,60]⟩,⟨[fr0,fr105,fr107,fr85,fr108,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr90,fr42,fr44,fr45,fr301,fr150,fr152,fr303,fr112,fr26],[8,24,24,22,24,160,56,11,8,11,32,56,33,16,11,16,64,2,32,20,149,22,24,16]⟩,⟨[fr0,fr105,fr107,fr123,fr108,fr20,fr32,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr43,fr149,fr44,fr45,fr151,fr307,fr112,fr26,fr126],[12,6,6,15,6,28,10,12,10,5,28,4,11,40,9,2,4,10,3,6,44,6,44,30]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr52,fr123,fr108,fr356,fr17,fr32,fr33,fr34,fr35,fr58,fr39,fr40,fr42,fr149,fr44,fr45,fr112,fr26,fr126],[4,32,16,16,4,196,31,16,33,132,8,32,8,8,64,78,8,24,8,16,8,16,94,128]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr52,fr123,fr108,fr356,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr112,fr26,fr126],[4,32,16,16,4,100,15,16,25,164,24,32,24,8,64,46,24,24,8,16,8,16,62,80]⟩,⟨[fr0,fr105,fr107,fr1,fr108,fr401,fr3,fr20,fr32,fr33,fr34,fr35,fr36,fr38,fr40,fr41,fr42,fr43,fr44,fr45,fr151,fr112],[4,2,2,3,2,1,8,8,4,4,4,3,12,4,9,14,3,2,6,1,2,2]⟩,⟨[fr416,fr417,fr105,fr418,fr107,fr367,fr53,fr116,fr54,fr55,fr56,fr20,fr32,fr34,fr80,fr36,fr419,fr38,fr40,fr82,fr61,fr42,fr83,fr44,fr45],[56,56,56,8,56,8,30,5,64,70,12,68,30,30,32,120,4,24,113,16,127,28,12,64,14]⟩,⟨[fr0,fr404,fr437,fr107,fr123,fr108,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr12,fr90,fr15,fr25,fr301,fr18,fr438,fr439,fr26,fr126],[124,428,138,138,248,138,608,400,112,124,112,145,400,102,190,608,131,138,290,76,290,138,772,496]⟩,⟨[fr0,fr404,fr445,fr123,fr2,fr27,fr446,fr6,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr13,fr90,fr15,fr17,fr25,fr301,fr448,fr143,fr26,fr126],[16,12,6,17,32,8,7,12,16,12,8,32,3,28,4,8,38,8,16,7,20,14,72,58,20]⟩,⟨[fr103,fr105,fr107,fr85,fr53,fr108,fr120,fr54,fr68,fr56,fr17,fr32,fr34,fr80,fr110,fr59,fr61,fr42,fr86,fr44,fr111,fr112,fr121],[77,308,308,77,200,308,406,592,72,1032,2672,257,257,174,1048,888,514,154,462,348,20,308,412]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr108,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr90,fr42,fr149,fr45,fr150,fr469,fr470,fr471,fr472,fr112],[1921,580,4876,4876,1921,4048,10240,7024,1581,992,2180,2478,7024,380,3296,2314,82,1054,1280,4464,1984,599,1652,4048]⟩,⟨[fr0,fr445,fr2,fr3,fr4,fr446,fr6,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr13,fr14,fr90,fr15,fr30,fr17,fr25,fr301,fr448,fr143,fr26],[12,34,68,48,2,24,37,12,37,56,136,17,180,73,14,48,23,6,42,112,3,48,48,225,112]⟩,⟨[fr75,fr0,fr486,fr79,fr52,fr123,fr344,fr20,fr32,fr487,fr33,fr34,fr35,fr58,fr488,fr39,fr42,fr43,fr149,fr44,fr45,fr141,fr47,fr26,fr126],[4,96,8,4,660,107,109,372,24,8,96,24,40,224,4,294,72,16,8,80,12,16,48,294,400]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr52,fr123,fr108,fr356,fr17,fr32,fr33,fr34,fr35,fr58,fr39,fr40,fr42,fr149,fr44,fr45,fr112,fr26,fr126],[4,32,16,16,4,196,31,16,33,132,8,32,8,8,64,78,8,24,8,16,8,16,94,128]⟩,⟨[fr103,fr0,fr105,fr107,fr85,fr52,fr123,fr108,fr356,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr112,fr26,fr126],[4,32,16,16,4,100,15,16,25,164,24,32,24,8,64,46,24,24,8,16,8,16,62,80]⟩,⟨[fr75,fr76,fr77,fr78,fr79,fr53,fr116,fr54,fr55,fr32,fr34,fr80,fr36,fr81,fr38,fr40,fr82,fr61,fr42,fr83,fr44,fr513,fr514],[1,4,4,4,1,3,1,8,8,3,3,4,12,4,4,8,2,12,2,2,8,2,0]⟩,⟨[fr75,fr76,fr77,fr78,fr79,fr346,fr54,fr32,fr34,fr80,fr36,fr81,fr38,fr59,fr82,fr61,fr242,fr42,fr83,fr44,fr513,fr514,fr307,fr74,fr121],[1,4,4,4,1,6,8,4,4,6,16,8,8,3,2,4,19,2,4,12,4,0,27,20,12]⟩,⟨[fr416,fr417,fr105,fr418,fr107,fr53,fr54,fr55,fr56,fr20,fr32,fr34,fr80,fr36,fr419,fr512,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr513,fr514],[20,20,20,4,20,12,40,24,12,32,12,12,14,48,2,3,8,6,31,10,46,10,4,28,10,0]⟩,⟨[fr0,fr404,fr405,fr558,fr27,fr1,fr137,fr2,fr3,fr5,fr559,fr7,fr8,fr9,fr10,fr11,fr12,fr14,fr15,fr16,fr17,fr25,fr18,fr406],[264,172,172,56,172,172,172,320,344,344,56,264,56,126,608,212,803,700,218,126,252,109,40,172]⟩,⟨[fr0,fr417,fr428,fr418,fr27,fr137,fr54,fr561,fr17,fr562,fr33,fr34,fr35,fr110,fr39,fr40,fr41,fr42,fr44,fr45,fr150,fr398,fr146],[828,1884,678,812,678,678,812,50,2484,812,828,812,403,2484,692,942,2156,753,806,678,64,1206,678]⟩,⟨[fr416,fr417,fr105,fr418,fr107,fr367,fr53,fr116,fr54,fr55,fr56,fr20,fr562,fr34,fr80,fr36,fr81,fr38,fr40,fr82,fr61,fr42,fr83,fr44,fr45],[68,68,68,38,68,16,38,21,40,118,2,4,38,38,42,152,32,48,100,10,177,34,24,84,25]⟩]
private theorem frk3:FQ.allOk 24 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr171,fr88,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr96,fr98,fr99,fr100,fr372,fr102,fr222],[12,5,14,44,2,32,28,56,8,28,3,28,8,3,8,16,18]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr417,fr736,fr769,fr90,fr212,fr201,fr623,fr278,fr770,fr771,fr772,fr330,fr773,fr774,fr332,fr775,fr704],[12,0,2,4,16,3,8,1,4,2,4,8,4,4,4,2,2]⟩,⟨[fr827,fr828,fr0,fr829,fr2,fr830,fr831,fr604,fr832,fr242,fr102,fr833,fr834,fr835,fr836,fr74],[0,4,12,7,3,7,12,7,4,4,4,4,4,4,8,8]⟩,⟨[fr884,fr885,fr886,fr887,fr888,fr889,fr186],[16,3,9,6,16,8,16]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩,⟨[fr0,fr957,fr801,fr55,fr958,fr959,fr803,fr804,fr960,fr807,fr961,fr962,fr963,fr964,fr965],[4,1,5,4,2,1,4,1,8,2,4,4,4,2,4]⟩,⟨[fr0,fr957,fr801,fr55,fr958,fr959,fr803,fr804,fr960,fr961,fr962,fr975,fr964,fr410,fr965],[4,1,5,4,2,1,4,1,8,4,4,2,2,4,4]⟩,⟨[fr171,fr88,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr96,fr98,fr99,fr100,fr372,fr102,fr222],[12,5,14,44,2,32,28,56,8,28,3,28,8,3,8,16,18]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr892,fr185,fr894,fr1174,fr1175],[1,8,3,8,2]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩,⟨[fr1373,fr1374,fr56,fr1375,fr990,fr1376,fr604,fr1377,fr1378,fr833,fr1379,fr1380,fr741,fr1381,fr222],[4,4,4,8,9,16,4,32,4,8,5,16,8,12,8]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩,⟨[fr1436,fr55,fr5,fr938,fr838,fr674,fr63,fr1422,fr1423,fr1312,fr390,fr1437,fr1438,fr1439,fr1440,fr1441],[1,2,9,13,14,1,3,0,1,13,6,3,13,13,6,28]⟩,⟨[fr55,fr56,fr1481,fr1482,fr1483,fr806,fr1484,fr1485,fr1486,fr1487,fr962,fr1488,fr1489,fr1490,fr1491],[2,1,6,2,4,1,6,1,1,0,2,4,7,7,14]⟩,⟨[fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr52,fr99,fr100,fr101,fr102],[9,44,18,2,4,44,16,44,7,16,8,22,8,29,8,32]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩,⟨[fr1373,fr90,fr1375,fr990,fr1376,fr604,fr1377,fr1446,fr1608,fr1609,fr1610,fr992,fr291,fr1611,fr1451,fr1612,fr741],[3,4,2,3,12,3,8,1,11,0,4,12,14,2,2,6,4]⟩,⟨[fr496,fr830,fr1666,fr1378,fr1667,fr1668,fr1669,fr1670,fr1671,fr834,fr1672,fr1673],[608,280,304,288,496,299,584,160,331,224,608,40]⟩,⟨[fr892,fr893,fr185,fr894,fr895],[1,8,8,3,2]⟩]
private theorem frk4:FQ.allOk 17 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr103,fr104,fr105,fr106,fr107,fr85,fr53,fr108,fr109,fr54,fr55,fr56,fr32,fr34,fr80,fr110,fr59,fr40,fr61,fr42,fr86,fr44,fr111,fr112],[1,44,4,44,4,1,4,4,2,32,12,4,1,1,6,8,4,4,6,2,6,12,4,4]⟩,⟨[fr75,fr113,fr114,fr77,fr78,fr79,fr53,fr115,fr116,fr54,fr55,fr20,fr32,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr83,fr44,fr111,fr117],[1,0,42,4,4,1,28,4,16,32,88,40,25,25,54,104,96,48,42,92,2,48,108,4,4]⟩,⟨[fr75,fr118,fr119,fr77,fr78,fr79,fr53,fr115,fr54,fr55,fr68,fr32,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr83,fr44,fr117,fr74],[1,20,3,4,4,1,2,4,6,4,1,5,5,5,20,6,5,5,15,2,3,10,4,4]⟩,⟨[fr0,fr304,fr78,fr79,fr123,fr115,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr16,fr17,fr25,fr301,fr18,fr142,fr305,fr306,fr126],[48,68,68,123,38,68,352,184,47,48,47,78,184,65,58,58,112,156,12,212,44,352,123,68,76]⟩,⟨[fr122,fr0,fr404,fr304,fr78,fr79,fr123,fr115,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr90,fr15,fr17,fr25,fr301,fr18,fr143,fr306,fr26,fr126],[10,124,132,74,74,10,248,74,96,272,96,124,96,49,272,582,99,98,64,49,12,486,74,595,496]⟩,⟨[fr75,fr76,fr455,fr77,fr78,fr79,fr367,fr53,fr54,fr55,fr56,fr20,fr32,fr34,fr80,fr36,fr456,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44],[7,36,4,36,36,7,4,21,48,42,20,52,21,21,24,84,2,20,14,47,12,83,18,10,48]⟩,⟨[fr103,fr104,fr105,fr106,fr107,fr85,fr53,fr108,fr109,fr54,fr55,fr56,fr32,fr34,fr80,fr110,fr59,fr40,fr61,fr42,fr86,fr44,fr111,fr112],[1,44,4,44,4,1,4,4,2,32,12,4,1,1,6,8,4,4,6,2,6,12,4,4]⟩,⟨[fr75,fr113,fr114,fr77,fr78,fr79,fr53,fr115,fr116,fr54,fr55,fr20,fr32,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr83,fr44,fr111,fr117],[1,0,42,4,4,1,28,4,16,32,88,40,25,25,54,104,96,48,42,92,2,48,108,4,4]⟩,⟨[fr75,fr118,fr119,fr77,fr78,fr79,fr53,fr115,fr54,fr55,fr68,fr32,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr83,fr44,fr117,fr74],[1,20,3,4,4,1,2,4,6,4,1,5,5,5,20,6,5,5,15,2,3,10,4,4]⟩,⟨[fr122,fr0,fr304,fr78,fr79,fr123,fr115,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr16,fr17,fr25,fr18,fr163,fr306,fr26,fr126],[61,288,244,244,61,310,244,800,776,241,288,241,222,776,964,266,266,222,444,72,100,800,244,1108,620]⟩,⟨[fr75,fr0,fr77,fr78,fr79,fr123,fr115,fr20,fr32,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr43,fr149,fr44,fr45,fr307,fr117,fr26,fr126],[3,24,12,12,3,30,12,52,19,24,19,8,52,4,20,76,18,2,4,16,6,80,12,86,60]⟩,⟨[fr75,fr76,fr455,fr77,fr78,fr79,fr367,fr53,fr116,fr54,fr55,fr20,fr32,fr34,fr80,fr36,fr456,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44],[11,68,12,68,68,11,12,43,15,64,116,16,43,43,52,172,6,60,2,116,16,184,34,30,104]⟩,⟨[fr0,fr105,fr106,fr107,fr1,fr108,fr3,fr5,fr20,fr560,fr33,fr34,fr35,fr36,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr187,fr112],[4,2,4,2,4,2,8,8,12,4,4,4,3,12,4,6,1,14,3,2,6,1,2,2]⟩,⟨[fr455,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr585,fr112],[6,4,3,4,6,6,1,6,6,7,24,6,11,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr588,fr112],[6,4,4,3,4,6,6,1,6,6,24,6,7,18,2,5,3,14,4,4,7,4]⟩,⟨[fr455,fr105,fr107,fr53,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr589,fr112],[6,4,4,3,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr106,fr107,fr53,fr108,fr54,fr55,fr56,fr20,fr560,fr34,fr80,fr36,fr59,fr61,fr42,fr83,fr86,fr44,fr111,fr584,fr152,fr112],[2,4,1,4,6,4,32,12,10,8,3,3,10,16,14,10,2,4,4,20,4,8,41,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr427,fr591,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,7,18,2,5,3,6,14,4,10,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr584,fr592,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr593,fr112],[6,4,4,3,4,6,6,1,6,6,7,6,7,18,2,5,3,14,4,4,24,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr83,fr44,fr427,fr584,fr599,fr600,fr112],[153,84,84,81,84,126,162,21,9,153,153,196,612,117,246,347,168,420,111,219,28,18,84]⟩,⟨[fr636,fr170,fr637,fr27,fr137,fr89,fr638,fr17,fr639,fr640,fr173,fr641,fr176,fr242,fr161,fr262,fr69,fr320,fr642,fr399,fr643,fr644,fr645,fr182],[16,24,1,24,24,36,6,4,7,17,17,68,13,16,56,19,8,16,14,8,36,7,8,24]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr646,fr112],[6,4,4,3,4,6,6,1,6,7,24,6,7,18,2,5,3,14,4,4,6,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr647,fr112],[6,4,4,3,4,6,6,1,6,7,24,6,7,18,2,5,3,14,4,4,6,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr42,fr83,fr86,fr44,fr427,fr584,fr648,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,2,5,3,14,4,4,18,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr427,fr584,fr397,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,4,4,14,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr86,fr44,fr427,fr584,fr653,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,3,14,4,4,5,4]⟩,⟨[fr455,fr105,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr654,fr112],[6,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr106,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr515,fr112],[2,4,2,4,3,4,6,6,1,4,4,4,3,16,2,3,14,2,1,7,6,6,8,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr55,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr427,fr111,fr206,fr112],[2,2,2,3,2,6,4,2,2,2,6,10,6,8,6,1,3,1,14,12,1,2,16,2]⟩,⟨[fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr111,fr658,fr112],[32,32,27,32,74,54,7,8,4,46,46,61,188,82,111,138,16,41,23,122,30,4,46,32]⟩,⟨[fr103,fr0,fr904,fr105,fr106,fr107,fr85,fr108,fr54,fr560,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr44,fr45,fr150,fr148,fr152,fr112,fr26],[6,8,6,8,1,8,6,8,32,7,8,7,8,24,12,16,8,16,2,4,28,31,8,16]⟩]
private theorem frk5:FQ.allOk 25 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr122,fr0,fr79,fr123,fr2,fr6,fr124,fr7,fr8,fr9,fr10,fr11,fr12,fr14,fr15,fr30,fr17,fr125,fr18,fr19,fr26,fr126],[4,16,4,5,64,2,4,16,2,24,64,50,35,39,16,8,48,8,8,16,34,2]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr144,fr0,fr145,fr27,fr67,fr123,fr137,fr2,fr4,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr146,fr26,fr126],[28,72,112,112,28,154,112,582,1,72,128,302,211,54,280,92,132,256,18,72,112,529,308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr170,fr27,fr171,fr137,fr44,fr172,fr173,fr174,fr175,fr176,fr177,fr161,fr69,fr178,fr179,fr180,fr164,fr181,fr182,fr74,fr121],[12,12,24,12,48,12,12,6,48,48,6,9,12,12,8,12,3,20,12,78,48]⟩,⟨[fr289,fr170,fr27,fr67,fr171,fr137,fr44,fr172,fr173,fr174,fr175,fr159,fr176,fr177,fr69,fr290,fr276,fr291,fr181,fr182,fr74,fr121],[4,8,8,16,4,8,44,11,11,4,44,1,32,12,8,8,7,12,5,8,8,20]⟩,⟨[fr0,fr139,fr2,fr3,fr27,fr312,fr6,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr314,fr315,fr26],[36,3,96,26,64,10,36,36,36,22,76,40,145,22,58,2,44,9,20,20,2,34,20,60]⟩,⟨[fr0,fr139,fr2,fr3,fr312,fr6,fr7,fr8,fr9,fr28,fr316,fr29,fr11,fr13,fr14,fr90,fr17,fr25,fr301,fr313,fr18,fr317,fr318,fr26],[348,324,4272,1416,384,484,348,484,770,1688,196,1536,12,955,125,560,1540,136,768,768,100,87,396,1712]⟩,⟨[fr0,fr139,fr3,fr312,fr6,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr16,fr17,fr25,fr301,fr313,fr18,fr314,fr317,fr319,fr320,fr142,fr26],[48,13,28,1,50,48,50,8,52,4,4,22,20,16,12,2,2,6,106,12,52,28,128,34]⟩,⟨[fr0,fr2,fr3,fr312,fr6,fr7,fr8,fr9,fr28,fr316,fr22,fr29,fr13,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr334,fr319,fr335,fr26],[160,16,54,27,44,160,44,4,16,8,23,108,1,4,80,4,8,42,54,54,3,40,76,62]⟩,⟨[fr0,fr2,fr3,fr27,fr312,fr6,fr7,fr8,fr9,fr28,fr22,fr29,fr13,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr317,fr336,fr26],[860,3880,680,2080,340,690,860,690,790,2080,35,1360,764,790,122,180,1580,215,680,680,180,154,710,1900]⟩,⟨[fr0,fr139,fr2,fr3,fr27,fr312,fr6,fr7,fr8,fr9,fr28,fr29,fr13,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr314,fr342,fr26],[288,24,768,208,512,80,288,288,288,131,608,320,160,176,9,16,352,72,160,160,16,272,90,480]⟩,⟨[fr0,fr139,fr2,fr3,fr27,fr312,fr6,fr7,fr8,fr9,fr28,fr22,fr29,fr11,fr13,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr343,fr26],[164,104,1912,644,176,218,6,164,6,346,592,111,872,346,214,82,132,692,41,436,436,132,600,864]⟩,⟨[fr75,fr0,fr79,fr52,fr123,fr344,fr20,fr32,fr345,fr33,fr34,fr35,fr58,fr37,fr39,fr42,fr43,fr44,fr45,fr125,fr47,fr26,fr126],[2,24,2,164,27,27,100,6,2,24,6,10,56,4,74,18,4,20,4,4,12,74,100]⟩,⟨[fr0,fr404,fr405,fr27,fr1,fr137,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr14,fr15,fr16,fr17,fr25,fr18,fr406],[264,172,172,172,172,172,320,344,288,56,264,56,126,608,156,915,700,218,126,252,109,40,172]⟩,⟨[fr417,fr428,fr27,fr53,fr137,fr120,fr54,fr68,fr56,fr17,fr32,fr34,fr80,fr110,fr59,fr42,fr86,fr44,fr45,fr427,fr111,fr146,fr121],[336,194,194,112,194,422,746,31,942,2262,126,126,167,574,951,97,220,334,84,71,70,194,620]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr0,fr417,fr145,fr27,fr123,fr137,fr2,fr17,fr128,fr129,fr444,fr11,fr12,fr90,fr132,fr44,fr134,fr301,fr135,fr332,fr146,fr26,fr126],[4,20,6,6,8,6,32,16,4,7,16,10,18,16,5,14,6,7,4,16,6,21,16]⟩,⟨[fr0,fr404,fr138,fr123,fr2,fr3,fr27,fr312,fr6,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr15,fr17,fr25,fr301,fr313,fr18,fr142,fr26],[452,668,4,67,4864,420,1560,277,420,452,420,886,1560,1108,1022,552,226,1772,280,888,554,332,1548,1466]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr6,fr124,fr7,fr8,fr9,fr10,fr11,fr12,fr14,fr15,fr30,fr17,fr125,fr18,fr19,fr26,fr126],[4,16,4,5,64,2,4,16,2,24,64,50,35,39,16,8,48,8,8,16,34,2]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr144,fr0,fr145,fr27,fr67,fr123,fr137,fr2,fr4,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr146,fr26,fr126],[28,72,112,112,28,154,112,582,1,72,128,302,211,54,280,92,132,256,18,72,112,529,308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr289,fr170,fr27,fr67,fr137,fr89,fr44,fr172,fr173,fr174,fr175,fr176,fr242,fr177,fr161,fr69,fr376,fr163,fr291,fr461,fr182,fr74],[1,4,4,1,4,8,25,6,6,3,25,12,5,2,3,6,1,8,11,3,4,8]⟩,⟨[fr289,fr170,fr27,fr67,fr137,fr89,fr44,fr172,fr173,fr174,fr175,fr242,fr177,fr161,fr69,fr441,fr376,fr163,fr291,fr462,fr182,fr74],[3,12,12,3,4,32,16,3,3,6,16,8,2,6,12,2,4,40,8,8,4,8]⟩,⟨[fr0,fr428,fr27,fr137,fr54,fr17,fr32,fr34,fr35,fr110,fr90,fr42,fr149,fr44,fr45,fr150,fr152,fr168,fr463,fr403,fr464,fr146,fr26],[36,72,72,20,16,134,42,33,3,134,22,1,48,24,4,2,32,58,20,18,9,20,112]⟩,⟨[fr0,fr428,fr27,fr137,fr54,fr17,fr32,fr34,fr35,fr110,fr39,fr90,fr149,fr150,fr152,fr465,fr168,fr466,fr463,fr403,fr467,fr468,fr146],[6,12,12,6,168,47,8,8,16,47,7,8,24,21,581,124,113,36,18,4,6,12,6]⟩,⟨[fr103,fr0,fr85,fr137,fr54,fr17,fr32,fr33,fr34,fr35,fr110,fr39,fr42,fr149,fr44,fr45,fr150,fr152,fr333,fr403,fr478,fr479,fr26],[12,56,12,96,544,248,59,104,59,102,248,164,34,116,232,2,68,497,1,28,48,96,192]⟩,⟨[fr0,fr2,fr3,fr4,fr27,fr312,fr6,fr8,fr9,fr28,fr29,fr11,fr13,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr480,fr26],[372,1916,314,14,1084,157,346,346,386,1084,628,712,314,413,32,186,128,772,93,314,314,72,372,900]⟩,⟨[fr0,fr139,fr2,fr3,fr312,fr6,fr7,fr8,fr9,fr28,fr29,fr13,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr333,fr142,fr26],[20,18,184,58,11,20,20,20,34,72,44,22,25,34,10,12,68,5,22,22,12,8,98,66]⟩,⟨[fr0,fr2,fr3,fr4,fr27,fr312,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr313,fr18,fr485,fr26],[372,1916,314,14,1084,157,372,346,386,1084,628,686,314,413,32,186,128,772,93,314,314,72,346,900]⟩]
private theorem frk6:FQ.allOk 23 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr183,fr184,fr185,fr186,fr187,fr188,fr189,fr190],[12,2,16,12,6,4,3,9]⟩,⟨[fr184,fr185,fr191,fr188,fr192,fr193],[2,16,6,4,3,3]⟩,⟨[fr5,fr102,fr198,fr199,fr200,fr201,fr202,fr186,fr187,fr203,fr204,fr205,fr206,fr207],[96,12,18,12,24,18,12,84,6,12,12,7,23,24]⟩,⟨[fr183,fr0,fr292,fr239,fr285,fr209,fr293,fr244,fr186,fr206,fr294,fr190,fr295,fr296,fr74,fr121],[4,16,2,4,16,4,8,4,16,8,1,4,1,2,4,8]⟩,⟨[fr337,fr338,fr339,fr340,fr341],[5,8,15,10,8]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr533,fr171,fr88,fr89,fr90,fr91,fr92,fr361,fr534,fr98,fr52,fr363,fr100,fr93,fr518,fr519,fr328],[16,6,1,44,2,2,10,8,28,14,21,8,13,16,8,0,8]⟩,⟨[fr533,fr171,fr358,fr89,fr91,fr361,fr534,fr98,fr52,fr363,fr100,fr93,fr518,fr519,fr328,fr207,fr222],[8,8,2,22,1,4,14,7,8,4,4,8,4,0,4,5,4]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr601,fr88,fr90,fr602,fr603,fr604,fr605,fr606,fr607,fr328,fr608,fr609,fr610,fr611],[2,1,2,1,2,2,8,5,18,6,48,8,5,1]⟩,⟨[fr183,fr412,fr736,fr421,fr327,fr425,fr328,fr542,fr278,fr757,fr758,fr46,fr222],[4,0,8,1,2,1,13,2,1,1,2,8,2]⟩,⟨[fr440,fr736,fr93,fr198,fr776,fr327,fr777,fr12,fr774,fr778,fr779,fr46,fr333,fr207,fr222],[0,1,6,1,2,2,1,2,2,1,2,4,4,1,2]⟩,⟨[fr440,fr736,fr358,fr93,fr198,fr776,fr200,fr327,fr777,fr12,fr774,fr780,fr333,fr207,fr222],[0,1,1,2,1,2,2,2,1,2,2,2,4,3,2]⟩,⟨[fr986,fr0,fr987,fr988,fr989,fr90,fr990,fr831,fr604,fr991,fr151,fr165,fr992,fr178,fr993],[4,4,1,4,4,8,1,4,1,4,8,15,4,12,8]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr0,fr987,fr1324,fr242,fr990,fr831,fr604,fr991,fr1325,fr165,fr542,fr1326,fr331,fr1327,fr1328],[4,1,4,12,1,4,1,4,4,11,4,4,4,8,4]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr337,fr338,fr176,fr340,fr1386],[2,3,1,1,3]⟩,⟨[fr986,fr1442,fr90,fr1443,fr1444,fr1445,fr1446,fr1447,fr1448,fr1449,fr1450,fr1451],[38,15,24,36,72,8,4,36,6,3,8,21]⟩,⟨[fr1460,fr90,fr1461,fr665,fr93,fr1400,fr1401,fr784,fr1462,fr1463,fr1464,fr213,fr1465,fr1333,fr1466],[1,2,11,1,3,0,1,6,8,11,24,11,5,35,16]⟩,⟨[fr986,fr242,fr1443,fr1444,fr1472,fr1415,fr102,fr1473,fr1447,fr1474,fr1475,fr1476,fr997,fr1451],[3,4,5,8,2,5,1,2,5,1,2,2,2,5]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr533,fr171,fr88,fr89,fr90,fr91,fr92,fr361,fr534,fr98,fr52,fr363,fr100,fr93,fr518,fr519,fr328],[16,6,1,44,2,2,10,8,28,14,21,8,13,16,8,0,8]⟩,⟨[fr533,fr171,fr358,fr89,fr91,fr361,fr534,fr98,fr52,fr363,fr100,fr93,fr518,fr519,fr328,fr207,fr222],[8,8,2,22,1,4,14,7,8,4,4,8,4,0,4,5,4]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩,⟨[fr90,fr92,fr1443,fr1444,fr1600,fr1415,fr1601,fr1602,fr1603,fr1604,fr1605,fr291,fr1606,fr1451,fr1607],[4,6,3,2,8,6,2,0,4,1,1,15,4,3,12]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr208,fr63,fr209,fr210,fr211,fr200,fr212,fr213,fr187,fr214,fr215,fr216,fr217,fr218,fr219,fr220,fr221,fr222],[7788,1012,253,649,1012,1298,5192,1298,1947,1298,1298,1038,253,1874,2090,4829,2596,6842]⟩,⟨[fr411,fr412,fr413,fr44,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr414],[4,4,4,4,4,2,8,4,4,2,8,2,11,2,8,2,4,1]⟩,⟨[fr411,fr412,fr413,fr44,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr414],[4,4,4,4,4,2,8,4,4,2,8,2,11,2,8,2,4,1]⟩,⟨[fr533,fr52,fr346,fr574,fr54,fr68,fr69,fr575,fr349,fr58,fr59,fr352,fr576,fr86,fr93,fr577,fr355,fr74,fr121],[4,36,7,6,6,1,24,1,4,18,21,2,2,2,8,2,4,17,24]⟩,⟨[fr404,fr736,fr620,fr737,fr622,fr209,fr210,fr241,fr738,fr200,fr212,fr327,fr739,fr703,fr278,fr740,fr207],[4,0,1,1,1,1,2,4,1,1,3,3,2,3,2,2,4]⟩,⟨[fr404,fr736,fr620,fr358,fr737,fr90,fr622,fr209,fr210,fr241,fr738,fr212,fr739,fr93,fr328,fr703,fr741,fr207],[12,4,2,1,3,4,2,2,4,8,2,6,4,8,2,6,10,4]⟩,⟨[fr404,fr736,fr742,fr737,fr90,fr622,fr209,fr210,fr241,fr212,fr327,fr739,fr93,fr703,fr186,fr207],[4,2,1,2,4,1,1,2,4,4,4,2,4,4,3,2]⟩,⟨[fr404,fr736,fr620,fr737,fr90,fr622,fr209,fr210,fr241,fr200,fr212,fr327,fr739,fr623,fr93,fr328,fr314,fr207],[4,2,1,1,2,1,1,2,4,1,3,3,2,1,4,1,4,1]⟩,⟨[fr404,fr736,fr620,fr737,fr90,fr622,fr209,fr210,fr738,fr200,fr212,fr327,fr739,fr93,fr703,fr278,fr747,fr207],[4,1,1,1,2,1,1,2,1,1,3,3,2,4,3,1,4,2]⟩,⟨[fr404,fr736,fr620,fr358,fr90,fr622,fr209,fr210,fr241,fr738,fr212,fr327,fr739,fr93,fr703,fr278,fr748,fr207],[12,2,2,1,4,2,2,4,8,2,6,10,4,8,6,2,3,6]⟩,⟨[fr404,fr736,fr620,fr737,fr90,fr622,fr209,fr241,fr738,fr200,fr327,fr739,fr93,fr703,fr278,fr781,fr782,fr207],[4,1,1,1,2,1,1,4,1,1,3,2,4,3,1,13,2,2]⟩,⟨[fr404,fr736,fr620,fr737,fr90,fr622,fr209,fr210,fr241,fr738,fr200,fr327,fr739,fr93,fr703,fr278,fr783,fr207],[4,1,1,1,2,1,1,2,4,1,1,3,2,4,3,1,3,2]⟩,⟨[fr404,fr736,fr620,fr358,fr737,fr90,fr622,fr209,fr210,fr241,fr738,fr212,fr327,fr739,fr93,fr703,fr784,fr731],[12,5,2,1,3,4,2,2,4,8,2,6,10,4,8,6,1,6]⟩,⟨[fr404,fr736,fr620,fr737,fr90,fr622,fr209,fr210,fr241,fr738,fr200,fr212,fr327,fr93,fr328,fr703,fr785,fr207],[4,2,1,1,2,1,1,2,4,1,1,3,3,4,1,3,2,1]⟩,⟨[fr404,fr736,fr620,fr358,fr737,fr90,fr622,fr209,fr210,fr241,fr738,fr212,fr327,fr739,fr93,fr328,fr703,fr168],[12,8,2,1,3,4,2,2,4,8,2,6,10,4,8,6,6,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr90,fr63,fr244,fr796,fr667,fr26],[0,2,4,3,1,1,4,3,4,3,2,1,2,2,1,2,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr63,fr244,fr794,fr508,fr667,fr26],[0,2,4,3,1,1,4,3,4,3,2,1,2,1,2,2,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr209,fr793,fr665,fr90,fr63,fr244,fr794,fr797,fr667,fr26],[0,2,4,3,1,1,4,3,3,6,1,2,2,1,2,4,2,4]⟩,⟨[fr742,fr622,fr209,fr810,fr244,fr811,fr812,fr813,fr814,fr815,fr816,fr186,fr817,fr121],[3,3,3,8,4,4,16,16,16,16,1,9,1,16]⟩,⟨[fr790,fr818,fr0,fr742,fr208,fr55,fr622,fr285,fr209,fr819,fr63,fr820,fr821,fr811,fr822,fr816,fr731,fr823,fr74],[0,4,12,8,24,12,8,12,8,20,8,5,4,12,16,3,12,12,16]⟩,⟨[fr790,fr818,fr0,fr742,fr208,fr55,fr622,fr285,fr209,fr824,fr242,fr63,fr244,fr825,fr820,fr821,fr826,fr823,fr74],[0,16,8,11,15,16,11,8,11,24,8,8,4,1,9,8,4,16,16]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr209,fr665,fr90,fr63,fr244,fr794,fr879,fr880,fr667,fr26],[0,2,4,3,1,1,4,3,3,1,2,2,1,2,6,4,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr793,fr665,fr90,fr63,fr244,fr794,fr881,fr667,fr26],[0,2,4,3,1,1,4,3,4,2,1,2,2,1,2,3,2,4]⟩,⟨[fr790,fr791,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr90,fr63,fr244,fr794,fr730,fr667,fr26],[0,2,3,1,1,4,3,4,3,2,1,2,2,1,2,4,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr90,fr63,fr244,fr794,fr883,fr667],[0,2,4,3,1,1,4,3,4,3,2,1,2,2,1,2,4,2]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr90,fr244,fr794,fr888,fr667,fr26],[0,2,4,3,1,1,4,3,4,3,2,1,2,1,2,2,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr665,fr90,fr63,fr244,fr794,fr890,fr667,fr26],[0,2,4,3,1,1,4,3,6,3,1,2,2,1,2,2,2,4]⟩,⟨[fr790,fr791,fr0,fr742,fr208,fr792,fr3,fr622,fr285,fr209,fr793,fr665,fr90,fr63,fr244,fr794,fr891,fr26],[0,2,6,3,1,1,4,3,4,3,2,1,2,2,1,2,2,4]⟩,⟨[fr411,fr412,fr413,fr44,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr414],[4,4,4,4,4,2,8,4,4,2,8,2,11,2,8,2,4,1]⟩,⟨[fr404,fr736,fr742,fr737,fr90,fr622,fr209,fr210,fr241,fr212,fr327,fr739,fr93,fr703,fr186,fr207],[4,2,1,2,4,1,1,2,4,4,4,2,4,4,3,2]⟩,⟨[fr790,fr818,fr742,fr208,fr622,fr285,fr209,fr241,fr63,fr816,fr1223,fr46,fr1224,fr1225,fr1226,fr823,fr74],[0,4,7,35,7,4,7,24,8,8,4,12,4,8,8,8,16]⟩,⟨[fr790,fr818,fr0,fr742,fr55,fr622,fr285,fr209,fr241,fr242,fr816,fr1234,fr46,fr1235,fr822,fr186,fr1236,fr823,fr74],[0,4,8,11,32,11,12,11,32,32,8,8,20,12,16,9,4,16,16]⟩]
private theorem frk8:FQ.allOk 19 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr260,fr261,fr40,fr262,fr263,fr178,fr264,fr265,fr266,fr267,fr268,fr269,fr270],[8,48,48,30,6,8,20,3,4,24,9,6,36]⟩,⟨[fr1259,fr5,fr1260,fr1261,fr1262,fr1263,fr1264,fr1265,fr1266,fr1267],[1,5,2,1,4,1,8,2,4,2]⟩,⟨[fr1259,fr5,fr1260,fr1261,fr1262,fr1263,fr1264,fr1265,fr1266,fr1267],[1,5,2,1,4,1,8,2,4,2]⟩,⟨[fr1565,fr978,fr1566,fr980,fr755,fr1567,fr1568,fr1569,fr608,fr1570,fr992],[1,1,4,1,1,3,0,2,2,2,4]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr171,fr358,fr370,fr89,fr91,fr63,fr69,fr361,fr158,fr371,fr96,fr98,fr363,fr372,fr93,fr365,fr207,fr222],[156,33,63,352,16,224,204,64,224,24,18,114,64,76,128,6,146,192]⟩,⟨[fr499,fr171,fr358,fr426,fr89,fr91,fr93,fr63,fr94,fr95,fr500,fr96,fr98,fr99,fr372,fr102,fr328,fr207,fr222],[12,156,33,63,352,16,224,156,64,224,6,18,114,64,76,128,12,134,192]⟩,⟨[fr171,fr370,fr89,fr91,fr92,fr63,fr361,fr158,fr371,fr96,fr98,fr52,fr363,fr372,fr93,fr518,fr519,fr207,fr222],[30,12,44,2,6,28,8,28,24,3,12,9,8,20,16,12,0,10,24]⟩,⟨[fr171,fr370,fr89,fr91,fr92,fr63,fr361,fr158,fr371,fr96,fr98,fr52,fr363,fr372,fr93,fr518,fr519,fr207,fr222],[30,12,44,2,6,28,8,28,24,3,12,9,8,20,16,12,0,10,24]⟩,⟨[fr499,fr171,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr500,fr96,fr98,fr99,fr372,fr102,fr328,fr207,fr222],[6,78,48,176,8,66,112,144,32,112,3,9,90,32,38,64,6,34,96]⟩,⟨[fr499,fr171,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr500,fr96,fr98,fr99,fr372,fr102,fr328,fr207,fr222],[6,78,48,176,8,66,112,144,32,112,3,9,90,32,38,64,6,34,96]⟩,⟨[fr171,fr88,fr370,fr89,fr91,fr92,fr63,fr69,fr361,fr158,fr371,fr96,fr98,fr363,fr372,fr93,fr365,fr222],[78,20,68,176,8,146,112,248,32,112,12,9,130,32,38,64,3,96]⟩,⟨[fr171,fr358,fr370,fr89,fr91,fr63,fr69,fr361,fr158,fr371,fr96,fr98,fr363,fr372,fr93,fr365,fr207,fr222],[156,33,63,352,16,224,204,64,224,24,18,114,64,76,128,6,146,192]⟩,⟨[fr790,fr791,fr0,fr208,fr792,fr3,fr285,fr209,fr793,fr665,fr90,fr63,fr244,fr794,fr795,fr667,fr26],[0,4,8,2,2,8,8,6,4,11,4,4,2,4,3,4,8]⟩,⟨[fr798,fr799,fr0,fr800,fr801,fr55,fr802,fr803,fr804,fr805,fr806,fr242,fr93,fr807,fr808,fr809,fr355,fr74],[0,12,12,11,15,12,11,12,11,16,4,4,8,4,8,4,12,16]⟩,⟨[fr0,fr874,fr801,fr55,fr802,fr803,fr804,fr242,fr93,fr427,fr808,fr697,fr875,fr876,fr877,fr878,fr355],[4,6,6,2,3,2,3,2,2,6,2,3,2,4,2,2,2]⟩,⟨[fr798,fr799,fr0,fr874,fr800,fr55,fr802,fr803,fr804,fr805,fr806,fr242,fr93,fr807,fr427,fr808,fr168,fr355,fr74],[0,2,4,1,2,2,3,4,3,2,1,1,2,1,1,2,3,2,3]⟩,⟨[fr458,fr939,fr674,fr90,fr1024,fr1025,fr1026,fr1027],[12,2,16,9,18,3,9,4]⟩,⟨[fr1452,fr55,fr1453,fr63,fr1400,fr1401,fr784,fr1454,fr1455,fr1456,fr1457,fr151,fr1333,fr1458,fr1459],[3,6,3,6,0,3,5,3,5,15,2,14,9,10,14]⟩,⟨[fr1452,fr55,fr5,fr1453,fr1477,fr705,fr1176,fr1478,fr1400,fr1401,fr1454,fr1479,fr1480,fr1459],[1,2,2,3,6,11,1,6,0,1,3,3,2,2]⟩,⟨[fr171,fr370,fr89,fr91,fr92,fr63,fr361,fr158,fr371,fr96,fr98,fr52,fr363,fr372,fr93,fr518,fr519,fr207,fr222],[30,12,44,2,6,28,8,28,24,3,12,9,8,20,16,12,0,10,24]⟩,⟨[fr171,fr370,fr89,fr91,fr92,fr63,fr361,fr158,fr371,fr96,fr98,fr52,fr363,fr372,fr93,fr518,fr519,fr207,fr222],[30,12,44,2,6,28,8,28,24,3,12,9,8,20,16,12,0,10,24]⟩,⟨[fr499,fr171,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr500,fr96,fr98,fr99,fr372,fr102,fr328,fr207,fr222],[6,78,48,176,8,66,112,144,32,112,3,9,90,32,38,64,6,34,96]⟩,⟨[fr55,fr56,fr209,fr623,fr63,fr1494,fr1495,fr825,fr1654,fr820,fr1655,fr1656,fr1657,fr1658,fr1659],[20,8,4,4,4,4,0,5,1,4,4,8,4,12,5]⟩,⟨[fr0,fr1714,fr1715,fr5,fr1339,fr1716,fr285,fr209,fr705,fr63,fr1366,fr1494,fr1495,fr694,fr410,fr1717,fr126],[8,2,3,2,2,1,8,2,2,2,2,8,0,3,8,4,6]⟩,⟨[fr384,fr386,fr176,fr1749,fr1750,fr1751],[2,3,1,4,3,12]⟩,⟨[fr499,fr171,fr426,fr89,fr91,fr92,fr93,fr63,fr94,fr95,fr500,fr96,fr98,fr99,fr372,fr102,fr328,fr207,fr222],[6,78,48,176,8,66,112,144,32,112,3,9,90,32,38,64,6,34,96]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr208,fr88,fr420,fr92,fr102,fr421,fr422,fr423,fr200,fr424,fr425,fr40,fr222],[12,1,3,8,12,2,4,4,10,2,2,4,4]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr208,fr88,fr420,fr92,fr102,fr421,fr422,fr423,fr200,fr424,fr425,fr40,fr222],[12,1,3,8,12,2,4,4,10,2,2,4,4]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr595,fr596,fr597,fr598],[8,2,3,1]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr208,fr184,fr373,fr188,fr729],[16,1,3,2,8]⟩,⟨[fr759,fr760,fr761,fr762,fr763,fr764,fr242,fr603,fr765,fr766,fr606,fr767,fr607,fr52,fr178,fr768,fr741],[7,4,0,1,15,3,6,1,1,4,3,1,16,4,15,4,24]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr373,fr188,fr882],[1,3,2,8]⟩,⟨[fr184,fr185,fr594,fr188],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr595,fr598,fr597,fr596],[8,1,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr208,fr88,fr420,fr92,fr102,fr421,fr422,fr423,fr200,fr424,fr425,fr40,fr222],[12,1,3,8,12,2,4,4,10,2,2,4,4]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr598,fr595,fr597,fr596],[1,8,3,2]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr208,fr184,fr373,fr188,fr729],[16,1,3,2,8]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr407,fr92,fr408,fr409,fr410],[4,3,2,1,4]⟩]
private theorem frk12:FQ.allOk 4 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr489,fr0,fr490,fr108,fr40,fr123,fr491,fr2,fr4,fr20,fr107,fr6,fr492,fr7,fr8,fr9,fr21,fr493,fr11,fr12,fr15,fr24,fr17,fr494,fr19,fr26,fr126],[4,16,38,4,336,34,87,12,2,152,44,4,23,16,4,54,152,19,174,49,16,46,108,46,16,48,272]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr586,fr34,fr80,fr36,fr38,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr587,fr112],[12,8,8,6,8,12,12,2,12,7,12,14,48,12,43,4,10,6,28,8,8,7,8]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr650,fr560,fr34,fr80,fr36,fr38,fr42,fr83,fr86,fr44,fr427,fr584,fr651,fr652,fr112],[6,4,4,3,4,6,6,1,18,6,6,7,24,6,2,5,3,14,4,4,43,18,4]⟩,⟨[fr75,fr655,fr77,fr78,fr79,fr53,fr115,fr54,fr55,fr56,fr20,fr656,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr86,fr44,fr111,fr657,fr117],[1,2,8,8,1,8,8,64,16,15,8,2,2,12,16,79,15,2,8,4,14,24,8,79,8]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr17,fr25,fr18,fr142,fr911,fr306],[10,8,8,7,8,10,8,6,32,12,7,16,7,8,24,2,22,10,8,16,2,4,47,8,8]⟩,⟨[fr122,fr0,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr16,fr17,fr25,fr18,fr142,fr912,fr306,fr26],[2,8,7,8,2,8,6,32,12,7,8,7,8,24,10,22,10,8,8,16,2,4,39,8,8,16]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr16,fr17,fr25,fr18,fr142,fr480,fr306,fr26],[2,8,8,7,8,2,8,6,32,12,7,7,8,24,10,22,10,8,8,16,2,4,39,8,8,16]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr914,fr915,fr151,fr142,fr916,fr306],[224,400,324,303,324,324,112,992,224,303,400,303,286,936,448,912,362,724,100,124,112,224,76,801,264,324]⟩,⟨[fr0,fr304,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr927,fr151,fr142,fr925,fr928,fr916,fr306],[20,18,18,17,18,13,64,26,17,17,17,56,20,53,19,38,5,8,17,2,90,26,6,4,18]⟩,⟨[fr0,fr304,fr909,fr78,fr115,fr139,fr2,fr3,fr910,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr15,fr30,fr16,fr17,fr25,fr301,fr18,fr731,fr306],[164,90,162,90,90,123,64,246,162,164,162,127,492,148,525,246,127,74,24,254,41,254,8,598,90]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr17,fr25,fr18,fr142,fr911,fr306],[10,8,8,7,8,10,8,6,32,12,7,16,7,8,24,2,22,10,8,16,2,4,47,8,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr14,fr15,fr16,fr17,fr25,fr18,fr151,fr142,fr925,fr1014,fr1015,fr1016,fr306],[8,16,7,8,4,8,6,32,12,7,7,8,24,22,8,12,16,2,4,24,41,16,4,4,12,8]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr14,fr90,fr15,fr17,fr25,fr301,fr18,fr142,fr1017,fr1018,fr306,fr26],[12,8,20,7,20,8,6,32,12,7,8,7,8,24,22,12,8,16,2,20,4,49,12,12,8,20]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr14,fr90,fr15,fr17,fr25,fr18,fr1019,fr1020,fr925,fr306],[12,8,8,7,8,10,8,6,32,12,7,20,7,8,24,22,12,8,16,2,4,47,49,86,8]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr14,fr15,fr17,fr25,fr18,fr1019,fr1021,fr1022,fr1018,fr1023,fr306],[12,8,28,7,28,10,8,6,32,12,7,7,8,24,22,8,16,2,4,47,69,65,20,53,8]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr14,fr90,fr15,fr17,fr25,fr18,fr151,fr1019,fr1028,fr1021,fr1029,fr1018,fr306],[24,16,56,14,56,16,12,64,24,14,14,16,48,44,87,16,32,4,8,252,31,43,8,63,40,16]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr910,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr17,fr25,fr18,fr142,fr1019,fr1021,fr178,fr306],[2,8,8,7,8,10,8,6,32,7,7,8,24,10,22,2,8,16,2,4,43,4,4,12,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr142,fr1019,fr1021,fr1030,fr928,fr306],[8,8,7,8,10,6,32,12,7,7,8,24,8,22,8,16,2,4,43,4,6,8,4,8]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr25,fr18,fr142,fr1019,fr1021,fr657,fr306],[2,8,8,7,8,10,8,6,32,12,7,7,8,24,10,22,2,8,2,4,43,4,4,16,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr3,fr910,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr142,fr1019,fr1021,fr291,fr928,fr306],[8,8,7,8,10,8,6,12,7,7,8,24,8,22,8,16,2,4,43,4,6,32,4,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr14,fr15,fr17,fr25,fr18,fr142,fr1019,fr1021,fr1041,fr306],[8,8,7,8,10,8,6,32,12,7,8,7,8,24,22,8,16,2,4,43,4,6,12,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr8,fr9,fr277,fr14,fr15,fr17,fr25,fr18,fr142,fr1043,fr1014,fr928,fr1044,fr306,fr26],[8,16,7,8,2,8,6,32,12,7,7,8,24,22,8,16,2,4,39,4,4,12,10,8,16]⟩,⟨[fr0,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr142,fr1018,fr925,fr1045,fr306],[8,7,20,10,8,6,32,12,7,4,7,8,24,12,22,8,16,2,4,47,12,4,10,8]⟩,⟨[fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr18,fr142,fr1046,fr306],[8,8,7,8,10,8,6,32,12,7,8,7,8,24,22,12,8,12,16,2,16,4,47,10,8]⟩,⟨[fr0,fr105,fr106,fr107,fr108,fr3,fr1049,fr560,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr41,fr90,fr42,fr43,fr149,fr44,fr45,fr301,fr1050,fr307,fr112,fr26],[8,4,8,4,4,6,3,8,8,8,6,24,12,20,6,17,6,6,4,6,12,5,4,6,34,4,20]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr586,fr34,fr80,fr36,fr38,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr587,fr112],[12,8,8,6,8,12,12,2,12,7,12,14,48,12,43,4,10,6,28,8,8,7,8]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr650,fr560,fr34,fr80,fr36,fr38,fr42,fr83,fr86,fr44,fr427,fr584,fr651,fr652,fr112],[6,4,4,3,4,6,6,1,18,6,6,7,24,6,2,5,3,14,4,4,43,18,4]⟩,⟨[fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr650,fr560,fr34,fr80,fr36,fr38,fr42,fr83,fr86,fr44,fr427,fr1165,fr584,fr652,fr1166,fr112],[4,4,3,4,6,6,1,18,6,6,7,24,6,2,5,3,14,4,43,4,18,49,4]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr277,fr11,fr90,fr16,fr17,fr25,fr18,fr1245,fr1246,fr1247,fr142,fr306,fr26],[2,8,8,7,8,2,8,6,32,12,7,8,7,24,2,10,8,16,2,4,42,16,16,39,8,16]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr16,fr17,fr25,fr18,fr342,fr142,fr306,fr26],[6,24,24,21,24,6,24,18,96,36,21,24,21,16,72,6,2,30,24,48,6,12,16,117,24,48]⟩,⟨[fr0,fr1250,fr304,fr909,fr78,fr123,fr115,fr139,fr2,fr910,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr15,fr30,fr16,fr17,fr25,fr301,fr18,fr883,fr306],[656,246,396,270,396,123,396,123,544,516,656,516,280,1476,28,1326,738,526,14,450,560,164,48,68,1004,396]⟩,⟨[fr122,fr0,fr1349,fr304,fr909,fr78,fr79,fr123,fr115,fr2,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr17,fr25,fr18,fr148,fr306,fr26,fr126],[55,156,86,94,35,94,55,31,94,128,121,156,121,63,344,79,281,93,125,126,39,16,298,94,250,62]⟩]
private theorem frk13:FQ.allOk 26 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr0,fr454,fr52,fr123,fr344,fr20,fr32,fr345,fr33,fr34,fr35,fr36,fr402,fr39,fr41,fr17,fr42,fr149,fr44,fr45,fr125,fr47,fr26,fr126],[32,4,92,13,23,124,24,2,32,24,8,64,2,42,30,8,24,12,16,4,4,16,50,60]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr346,fr54,fr17,fr32,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr44,fr168,fr501,fr74,fr121],[21,84,84,84,21,12,168,228,57,57,28,228,6,42,2,60,84,60,28,108,24]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr54,fr17,fr32,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr44,fr427,fr111,fr502,fr74],[59,176,176,176,59,20,68,472,352,83,83,108,352,94,78,166,160,88,352,30,20,136,302]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr54,fr17,fr32,fr34,fr80,fr110,fr82,fr61,fr242,fr42,fr44,fr427,fr111,fr503,fr74,fr121],[59,176,176,176,59,20,68,472,352,83,83,108,352,78,166,254,88,216,30,20,94,302,136]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr109,fr54,fr17,fr32,fr34,fr80,fr110,fr82,fr61,fr42,fr44,fr427,fr111,fr520,fr74,fr121],[59,176,176,176,59,20,28,47,472,512,83,83,108,352,78,253,88,216,30,20,87,222,136]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr54,fr32,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr111,fr521,fr74,fr121],[41,164,164,164,41,36,128,544,73,73,118,328,104,64,64,288,82,54,236,36,82,456,92]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr109,fr54,fr55,fr32,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr86,fr111,fr522,fr152,fr74],[4,8,8,8,4,4,4,40,8,5,5,8,16,1,2,10,9,4,2,4,8,47,4]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr54,fr17,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr111,fr528,fr74,fr121],[41,164,164,164,41,20,62,448,328,77,102,328,153,72,154,83,82,30,204,20,77,308,124]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr52,fr120,fr54,fr56,fr17,fr32,fr34,fr80,fr110,fr532,fr59,fr82,fr42,fr86,fr44,fr513,fr514,fr74,fr121],[1,4,4,4,1,17,6,8,7,16,2,2,2,8,8,9,2,2,4,4,4,0,4,12]⟩,⟨[fr0,fr445,fr138,fr1,fr2,fr3,fr5,fr27,fr6,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr12,fr13,fr14,fr15,fr30,fr17,fr504,fr505],[76,12,12,41,80,82,48,116,60,76,60,44,164,6,36,34,91,20,167,38,18,88,38,0]⟩,⟨[fr0,fr445,fr138,fr1,fr139,fr2,fr3,fr27,fr6,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr12,fr13,fr14,fr15,fr30,fr17,fr504,fr505],[44,12,12,25,12,16,74,4,36,44,36,28,100,6,36,2,71,4,115,22,18,56,22,0]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr346,fr54,fr17,fr32,fr34,fr80,fr110,fr82,fr61,fr242,fr42,fr86,fr111,fr546,fr168,fr74,fr121],[41,164,164,164,41,4,68,352,520,129,129,86,520,80,172,224,82,6,4,86,192,304,136]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr32,fr34,fr80,fr110,fr82,fr61,fr242,fr42,fr86,fr44,fr111,fr549,fr74],[41,164,164,164,41,20,38,448,76,176,77,77,102,328,72,154,112,82,30,404,20,100,184]⟩,⟨[fr289,fr65,fr550,fr170,fr27,fr67,fr171,fr375,fr551,fr56,fr44,fr172,fr173,fr174,fr175,fr552,fr159,fr176,fr177,fr161,fr69,fr74,fr121],[1,12,4,12,12,1,39,4,14,17,40,4,4,2,16,2,21,2,6,10,4,8,28]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr417,fr400,fr346,fr54,fr68,fr20,fr557,fr564,fr34,fr80,fr36,fr59,fr242,fr17,fr42,fr44,fr45,fr427,fr565,fr111,fr142,fr84,fr74,fr121],[1164,252,717,1492,62,1148,252,97,252,334,1148,660,1240,388,194,668,194,388,194,140,426,388,1248,1240]⟩,⟨[fr417,fr400,fr346,fr54,fr68,fr20,fr557,fr564,fr34,fr80,fr36,fr59,fr566,fr242,fr17,fr42,fr44,fr45,fr427,fr565,fr111,fr143,fr84,fr121],[3660,252,717,1492,62,1148,252,97,252,334,1148,660,1248,1240,388,194,668,818,1636,194,140,1446,388,1240]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr440,fr392,fr567,fr20,fr79,fr89,fr44,fr568,fr173,fr174,fr175,fr159,fr52,fr177,fr69,fr441,fr427,fr376,fr163,fr443,fr74],[16,4,1,4,4,32,8,1,1,6,8,8,8,2,12,4,6,4,31,4,2]⟩,⟨[fr0,fr417,fr400,fr52,fr367,fr123,fr344,fr20,fr580,fr557,fr33,fr34,fr35,fr58,fr38,fr39,fr42,fr44,fr45,fr301,fr313,fr26,fr126],[12,4,3,51,4,8,7,28,1,3,12,3,2,16,4,20,6,4,4,4,2,24,28]⟩,⟨[fr0,fr417,fr400,fr52,fr367,fr123,fr344,fr20,fr580,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr42,fr44,fr45,fr301,fr313,fr26,fr126],[36,44,21,149,12,16,21,68,11,21,36,21,6,48,32,44,44,18,12,28,44,22,56,52]⟩,⟨[fr65,fr417,fr428,fr581,fr27,fr367,fr346,fr54,fr17,fr582,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr44,fr45,fr427,fr111,fr74,fr121],[76,124,76,34,76,16,47,248,152,34,34,54,152,62,30,43,94,38,108,31,24,16,162,94]⟩,⟨[fr612,fr53,fr79,fr54,fr55,fr68,fr582,fr34,fr613,fr110,fr72,fr59,fr61,fr614,fr69,fr427,fr615,fr616,fr617,fr618,fr619],[286,143,192,432,286,72,286,286,480,1144,366,602,858,384,960,306,402,5,192,248,192]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr44,fr69,fr441,fr301,fr125,fr675,fr508,fr676,fr26],[2,5,12,14,2,5,14,9,1,12,9,24,2,6,4,6,2,2,2,6,6,6,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr684,fr685,fr675,fr676,fr26],[2,5,12,14,2,6,9,6,12,9,24,2,6,6,24,6,2,4,20,12,6,6,8]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr125,fr187,fr686,fr675,fr151,fr676],[2,5,12,14,2,14,9,6,12,9,24,2,6,6,24,6,2,12,12,20,6,4,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr69,fr441,fr125,fr187,fr684,fr397,fr675,fr151,fr676,fr126],[2,5,12,14,2,9,6,12,9,24,2,6,6,6,2,12,12,20,24,6,4,6,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr728,fr675,fr676,fr26],[2,5,12,14,2,5,14,9,1,12,24,2,6,6,4,6,2,2,2,9,6,6,6]⟩,⟨[fr677,fr678,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr730,fr675,fr676,fr26],[2,5,14,2,5,14,9,1,12,9,24,2,6,6,4,6,2,2,2,12,6,6,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr675,fr731,fr676],[2,5,12,14,2,5,14,9,1,12,9,24,2,6,6,4,6,2,8,2,6,12,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr441,fr301,fr125,fr675,fr395,fr676,fr26],[2,5,12,14,2,5,14,9,1,12,9,24,2,6,6,4,2,2,2,6,6,6,6]⟩]
private theorem frk14:FQ.allOk 23 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr504,fr505,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,23,16,66,24,89,16,8,64,16,0,8]⟩,⟨[fr0,fr1,fr139,fr2,fr3,fr6,fr7,fr8,fr9,fr28,fr316,fr29,fr12,fr13,fr14,fr15,fr30,fr17,fr504,fr505],[4,3,1,8,8,4,4,4,4,12,4,4,8,2,12,2,2,8,4,0]⟩,⟨[fr122,fr0,fr79,fr138,fr123,fr457,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr22,fr14,fr15,fr17,fr504,fr505,fr301,fr18,fr508,fr26,fr126],[87,532,87,220,290,88,512,400,305,532,305,174,752,78,422,266,348,266,0,174,64,864,846,404]⟩,⟨[fr122,fr0,fr79,fr138,fr123,fr2,fr20,fr6,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr17,fr504,fr505,fr301,fr18,fr509,fr26,fr126],[9,20,9,20,20,64,64,19,20,19,18,64,28,28,40,10,36,10,0,18,8,12,62,40]⟩,⟨[fr122,fr0,fr79,fr138,fr457,fr2,fr3,fr6,fr7,fr8,fr9,fr277,fr90,fr15,fr16,fr17,fr504,fr505,fr301,fr18,fr510,fr142,fr511,fr26],[1,12,1,12,16,128,32,3,12,3,22,16,28,6,20,44,6,0,2,16,48,172,4,22]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr64,fr65,fr223,fr27,fr67,fr375,fr523,fr54,fr55,fr44,fr524,fr224,fr40,fr525,fr61,fr242,fr526,fr69,fr427,fr226,fr527,fr74],[30,96,96,96,30,8,45,240,90,12,56,192,177,44,177,60,48,480,104,8,184,184]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr20,fr6,fr7,fr8,fr9,fr21,fr22,fr23,fr12,fr13,fr14,fr15,fr24,fr17,fr504,fr505,fr26],[32,21,108,42,2,4,108,8,32,8,32,108,23,16,66,24,89,16,8,64,16,0,8]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr289,fr65,fr170,fr27,fr67,fr89,fr44,fr172,fr173,fr174,fr175,fr159,fr379,fr176,fr242,fr177,fr69,fr547,fr548,fr74],[2,8,8,8,2,16,16,4,4,4,16,2,4,13,2,4,16,1,5,8]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr0,fr400,fr1,fr401,fr3,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr47,fr26],[4,4,2,2,10,4,4,4,3,12,2,4,2,1,14,3,2,6,1,2,2]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr417,fr400,fr563,fr54,fr68,fr56,fr20,fr557,fr34,fr80,fr36,fr81,fr38,fr59,fr61,fr42,fr83,fr44,fr45,fr427,fr111,fr84,fr121],[468,98,189,536,20,378,936,98,98,148,444,132,60,602,41,66,30,296,117,234,52,132,246]⟩,⟨[fr429,fr0,fr417,fr85,fr123,fr2,fr4,fr430,fr128,fr129,fr10,fr11,fr12,fr14,fr132,fr431,fr16,fr44,fr432,fr135,fr47,fr26,fr126],[6,24,32,6,17,222,5,14,24,80,222,165,123,123,40,28,16,160,28,24,56,103,6]⟩,⟨[fr0,fr417,fr435,fr20,fr123,fr79,fr2,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr436,fr26,fr126],[8,12,12,12,16,12,64,8,14,32,20,15,32,10,14,28,5,8,12,56,32]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr0,fr400,fr1,fr3,fr5,fr20,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr41,fr42,fr43,fr44,fr45,fr307,fr47],[4,4,3,8,6,8,4,4,4,3,12,2,4,6,13,3,2,6,1,2,2]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr659,fr113,fr0,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr664,fr665,fr90,fr69,fr63,fr244,fr301,fr432,fr666,fr667,fr26],[2,5,12,14,2,5,14,9,1,12,9,2,6,6,4,6,2,2,2,6,6,6]⟩,⟨[fr103,fr678,fr0,fr400,fr85,fr724,fr3,fr557,fr33,fr34,fr110,fr357,fr41,fr90,fr42,fr44,fr45,fr301,fr725,fr403,fr47,fr26],[2,5,12,12,2,3,10,7,12,7,16,4,3,4,2,4,3,4,2,4,4,4]⟩,⟨[fr677,fr0,fr85,fr171,fr680,fr3,fr726,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr432,fr727,fr675,fr676,fr26],[2,12,2,22,5,14,1,12,9,24,2,6,6,4,6,2,2,2,9,6,6,6]⟩,⟨[fr0,fr937,fr20,fr79,fr938,fr939,fr940,fr483,fr673,fr674,fr387,fr941,fr63,fr942,fr943,fr944,fr151,fr393,fr945,fr250],[4,2,2,2,4,3,12,4,6,16,3,2,6,1,19,6,8,8,16,2]⟩,⟨[fr0,fr937,fr20,fr79,fr938,fr939,fr940,fr483,fr673,fr387,fr941,fr63,fr942,fr855,fr948,fr949,fr151,fr393,fr945,fr250],[28,14,14,14,28,21,84,28,42,21,14,80,7,21,91,38,56,322,112,14]⟩,⟨[fr103,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr41,fr90,fr42,fr44,fr45,fr152,fr956,fr47,fr26],[2,8,6,4,12,6,1,8,6,2,20,4,6,4,1,6,16,4,4]⟩,⟨[fr103,fr0,fr85,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr357,fr41,fr90,fr42,fr44,fr45,fr301,fr152,fr396,fr410,fr47,fr26],[4,28,4,10,32,19,28,19,6,48,4,58,12,18,12,6,8,28,19,4,12,16]⟩,⟨[fr103,fr0,fr85,fr52,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr301,fr1005,fr1006,fr997,fr26],[1,12,1,12,8,1,2,11,12,11,4,32,8,33,12,2,8,13,11,16,12,3]⟩,⟨[fr103,fr0,fr400,fr52,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr44,fr45,fr301,fr1009,fr47],[2,8,2,2,4,6,1,8,6,2,16,8,16,6,4,1,4,4,4]⟩,⟨[fr103,fr0,fr400,fr367,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr357,fr39,fr41,fr42,fr44,fr152,fr745],[4,4,5,4,2,4,5,2,4,5,2,16,4,4,18,6,4,3,8]⟩,⟨[fr103,fr0,fr400,fr52,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr90,fr42,fr44,fr45,fr1010,fr47,fr26],[2,8,6,34,4,12,6,1,8,6,2,16,4,6,4,1,20,4,4]⟩,⟨[fr103,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr152,fr730,fr47,fr26],[2,2,11,2,4,6,16,13,20,13,4,32,38,8,12,8,4,6,5,20,4,10]⟩,⟨[fr103,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr152,fr734,fr47,fr26],[2,20,2,11,2,4,6,16,13,13,4,32,38,8,12,8,4,6,5,20,4,10]⟩]
private theorem frk15:FQ.allOk 22 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr417,fr428,fr418,fr27,fr53,fr137,fr120,fr54,fr68,fr56,fr17,fr562,fr34,fr80,fr110,fr59,fr42,fr86,fr44,fr45,fr427,fr111,fr146,fr121],[672,194,126,194,28,194,338,746,31,732,1926,126,126,167,574,909,97,52,334,168,239,70,194,620]⟩,⟨[fr0,fr404,fr445,fr123,fr2,fr27,fr446,fr572,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr90,fr15,fr17,fr25,fr301,fr448,fr18,fr542,fr26,fr126],[52,40,44,35,344,144,23,44,52,44,66,144,92,112,46,24,26,132,23,66,46,20,107,188,24]⟩,⟨[fr0,fr404,fr445,fr123,fr139,fr2,fr446,fr572,fr7,fr8,fr9,fr28,fr29,fr11,fr573,fr13,fr90,fr15,fr17,fr25,fr301,fr448,fr18,fr543,fr126],[52,560,44,71,36,344,23,44,52,44,66,144,92,40,260,46,168,26,132,153,326,46,20,283,24]⟩,⟨[fr0,fr417,fr428,fr418,fr27,fr52,fr123,fr137,fr356,fr17,fr562,fr33,fr34,fr35,fr58,fr39,fr40,fr42,fr149,fr44,fr45,fr146,fr26,fr126],[8,4,4,2,4,50,8,4,8,32,2,8,2,2,16,20,1,6,2,4,3,4,24,32]⟩,⟨[fr417,fr428,fr418,fr27,fr52,fr346,fr137,fr120,fr54,fr68,fr17,fr562,fr34,fr80,fr110,fr59,fr42,fr44,fr45,fr427,fr111,fr146,fr74,fr121],[80,20,15,20,39,20,20,20,56,4,144,15,15,14,64,60,10,28,20,30,4,20,38,80]⟩,⟨[fr416,fr583,fr105,fr418,fr107,fr53,fr54,fr55,fr56,fr562,fr34,fr80,fr36,fr81,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr86,fr44,fr45,fr84],[26,13,26,3,26,16,44,34,15,16,16,18,64,6,12,8,15,11,63,14,6,11,36,1,2]⟩,⟨[fr629,fr237,fr20,fr53,fr79,fr55,fr56,fr630,fr631,fr209,fr323,fr185,fr632,fr623,fr63,fr427,fr287,fr633,fr634,fr635,fr250],[46,84,84,26,28,52,6,9,46,46,184,17,56,22,28,4,28,72,56,9,28]⟩,⟨[fr583,fr105,fr107,fr53,fr54,fr55,fr68,fr562,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr649],[6,4,4,3,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4]⟩,⟨[fr122,fr0,fr445,fr79,fr123,fr2,fr572,fr140,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr30,fr16,fr17,fr141,fr18,fr19,fr26,fr126],[16,66,8,16,25,276,8,16,66,8,100,264,215,122,1,154,66,32,3,200,32,34,66,152,16]⟩,⟨[fr75,fr733,fr0,fr581,fr79,fr401,fr3,fr582,fr487,fr34,fr35,fr36,fr37,fr41,fr90,fr17,fr42,fr44,fr45,fr301,fr141,fr734,fr47,fr26],[2,5,12,14,2,5,14,9,1,9,3,24,2,30,6,4,9,6,2,2,2,12,6,6]⟩,⟨[fr136,fr678,fr789,fr0,fr558,fr137,fr138,fr139,fr2,fr3,fr559,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr15,fr16,fr17,fr301,fr18,fr515,fr19,fr26],[4,32,0,4,3,4,4,12,64,28,3,4,3,12,16,93,12,16,4,4,24,8,8,93,4,8]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr906,fr641,fr907,fr673,fr674,fr90,fr177,fr908,fr69,fr441,fr148,fr393,fr182,fr26],[4,3,2,1,2,2,4,4,4,3,12,4,3,10,3,3,2,6,1,4,8,2,6]⟩,⟨[fr428,fr418,fr27,fr137,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr61,fr242,fr42,fr86,fr44,fr427,fr111,fr152,fr913,fr146,fr74],[4,1,4,4,4,32,8,1,1,6,8,4,8,2,8,4,18,4,39,8,4,30]⟩,⟨[fr0,fr170,fr637,fr27,fr67,fr137,fr640,fr671,fr173,fr906,fr175,fr673,fr674,fr177,fr917,fr69,fr441,fr918,fr919,fr920,fr151,fr921,fr182],[16,8,26,8,15,8,11,16,11,4,28,8,32,12,8,24,4,15,4,30,24,20,8]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr173,fr906,fr641,fr907,fr673,fr674,fr90,fr177,fr908,fr69,fr441,fr301,fr393,fr933,fr182,fr26],[4,3,2,1,2,2,4,4,3,12,4,7,10,3,3,2,6,1,2,8,4,2,4]⟩,⟨[fr0,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr906,fr641,fr907,fr673,fr674,fr177,fr908,fr69,fr441,fr934,fr151,fr393,fr182],[4,2,4,2,2,4,4,4,3,12,4,6,10,3,2,6,1,3,8,8,2]⟩,⟨[fr0,fr905,fr170,fr27,fr137,fr640,fr671,fr173,fr641,fr907,fr673,fr674,fr90,fr177,fr908,fr69,fr441,fr301,fr946,fr947,fr393,fr182,fr26],[12,13,6,6,6,13,12,12,36,12,5,30,13,9,6,18,3,8,1,9,21,6,6]⟩,⟨[fr0,fr905,fr170,fr27,fr137,fr640,fr671,fr906,fr641,fr907,fr673,fr674,fr90,fr177,fr908,fr69,fr441,fr301,fr946,fr728,fr393,fr182,fr26],[12,13,6,6,6,13,12,9,36,12,5,30,13,9,6,18,3,8,1,12,21,6,6]⟩,⟨[fr0,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr906,fr641,fr907,fr673,fr674,fr90,fr177,fr908,fr69,fr441,fr301,fr393,fr950,fr182,fr26],[4,2,1,2,2,4,4,4,3,12,4,6,10,3,3,2,6,1,2,8,3,2,4]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr906,fr641,fr907,fr673,fr674,fr90,fr908,fr69,fr441,fr301,fr393,fr735,fr182,fr26],[4,3,2,1,2,2,4,4,4,2,12,4,3,2,3,2,6,1,2,8,2,2,4]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr906,fr641,fr907,fr674,fr90,fr177,fr908,fr69,fr441,fr301,fr393,fr335,fr182,fr26],[4,3,2,1,2,2,4,4,4,3,12,4,10,6,3,2,6,1,2,8,3,2,4]⟩,⟨[fr0,fr445,fr40,fr123,fr139,fr2,fr3,fr446,fr572,fr952,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr15,fr17,fr25,fr301,fr448,fr18,fr152,fr26],[40,33,33,24,26,224,104,50,33,136,40,33,44,104,200,92,32,20,88,44,44,100,12,56,132]⟩,⟨[fr0,fr445,fr138,fr139,fr2,fr3,fr4,fr5,fr446,fr572,fr952,fr7,fr8,fr9,fr28,fr29,fr11,fr15,fr17,fr25,fr301,fr448,fr18,fr307,fr142],[34,99,218,126,1388,608,42,104,178,99,494,34,99,251,504,712,422,17,502,132,528,356,142,172,1185]⟩,⟨[fr0,fr445,fr138,fr123,fr2,fr3,fr4,fr446,fr572,fr952,fr7,fr8,fr9,fr28,fr316,fr29,fr11,fr90,fr15,fr17,fr25,fr301,fr448,fr143,fr26],[140,99,68,110,48,8,8,114,99,260,140,99,34,256,128,456,160,120,70,68,132,228,228,627,300]⟩,⟨[fr75,fr0,fr581,fr79,fr367,fr3,fr5,fr953,fr582,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr147,fr41,fr42,fr44,fr45,fr448,fr148,fr26],[21,12,7,21,4,6,19,3,7,12,7,2,16,8,12,23,36,13,6,4,5,6,96,20]⟩,⟨[fr75,fr0,fr581,fr367,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr39,fr41,fr27,fr42,fr44,fr45,fr301,fr448,fr152,fr584,fr26],[6,12,7,4,4,20,6,7,5,12,7,2,16,4,14,4,6,4,3,4,12,9,24,8]⟩,⟨[fr75,fr0,fr581,fr79,fr52,fr367,fr401,fr3,fr953,fr582,fr33,fr34,fr35,fr36,fr37,fr38,fr41,fr90,fr42,fr44,fr45,fr448,fr151,fr398],[4,36,21,4,9,12,10,28,4,21,36,21,6,48,4,16,54,12,18,12,10,8,8,40]⟩,⟨[fr75,fr0,fr581,fr79,fr367,fr401,fr3,fr953,fr582,fr34,fr35,fr36,fr38,fr39,fr41,fr90,fr42,fr44,fr45,fr301,fr448,fr1013,fr26],[1,12,7,1,4,4,10,1,7,7,2,16,4,11,19,5,6,4,3,4,2,12,8]⟩,⟨[fr64,fr1031,fr27,fr67,fr383,fr137,fr523,fr54,fr55,fr1032,fr451,fr1033,fr1034,fr59,fr242,fr452,fr63,fr1035,fr453,fr152,fr1036,fr615,fr1037,fr1038],[12,4,4,15,8,4,18,128,40,2,22,16,8,8,20,2,44,4,16,167,8,56,5,4]⟩,⟨[fr0,fr170,fr637,fr27,fr67,fr137,fr669,fr3,fr640,fr671,fr173,fr175,fr673,fr674,fr69,fr441,fr1039,fr1040,fr675,fr397,fr182,fr26],[8,4,6,4,3,4,2,4,6,4,6,16,4,2,4,2,1,2,4,8,4,4]⟩,⟨[fr0,fr558,fr137,fr457,fr2,fr3,fr559,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr18,fr142,fr1047,fr1048,fr26],[8,7,8,6,32,12,7,8,7,8,24,8,22,4,8,4,16,2,12,4,37,8,8,20]⟩,⟨[fr0,fr1051,fr428,fr27,fr52,fr123,fr137,fr356,fr17,fr562,fr33,fr34,fr35,fr58,fr39,fr42,fr149,fr44,fr45,fr146,fr26,fr126],[16,4,8,8,100,15,8,17,52,4,16,4,4,32,38,12,8,8,4,8,46,64]⟩]
private theorem frk16:FQ.allOk 24 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr412,fr569,fr358,fr44,fr570,fr209,fr322,fr323,fr326,fr200,fr424,fr327,fr571,fr63,fr244,fr328,fr333,fr207,fr222],[16,3,6,12,3,3,6,12,12,12,14,12,6,12,4,8,27,10,12]⟩,⟨[fr0,fr417,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr90,fr132,fr16,fr44,fr134,fr301,fr135,fr26,fr126],[18,14,87,538,13,254,18,97,254,24,36,79,222,9,63,194,8,7,18,286,174]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr620,fr88,fr90,fr92,fr621,fr622,fr209,fr241,fr201,fr623,fr328,fr624,fr343,fr608,fr625,fr626,fr627,fr628],[2,11,22,20,6,2,2,8,5,38,31,10,10,58,18,6,5,5]⟩,⟨[fr687,fr0,fr535,fr669,fr3,fr688,fr671,fr173,fr175,fr674,fr69,fr689,fr690,fr31,fr675,fr676,fr26],[5,4,8,4,6,3,4,3,8,4,2,4,2,4,2,2,4]⟩,⟨[fr284,fr569,fr238,fr208,fr90,fr570,fr209,fr241,fr718,fr327,fr63,fr328,fr719,fr720,fr721,fr722,fr723,fr207],[1,2,1,5,2,2,2,8,2,2,2,2,2,3,2,2,2,2]⟩,⟨[fr284,fr404,fr736,fr786,fr238,fr358,fr737,fr90,fr570,fr209,fr210,fr241,fr738,fr212,fr327,fr739,fr703,fr787,fr788],[1,20,8,3,1,2,5,16,3,3,6,12,4,9,16,6,8,10,32]⟩,⟨[fr0,fr837,fr535,fr669,fr3,fr688,fr173,fr838,fr674,fr90,fr69,fr301,fr839,fr840,fr841,fr842,fr843,fr163,fr676,fr26],[4,2,1,2,6,3,3,2,2,2,2,5,2,2,2,2,4,1,2,5]⟩,⟨[fr852,fr853,fr837,fr854,fr697,fr584,fr844,fr693,fr855,fr856,fr841,fr857,fr858,fr859,fr860,fr861,fr862,fr863,fr702,fr864,fr126],[0,18,12,24,8,12,88,96,90,60,140,188,30,65,24,63,32,8,32,208,8]⟩,⟨[fr852,fr865,fr0,fr866,fr535,fr171,fr55,fr688,fr671,fr173,fr867,fr242,fr177,fr69,fr868,fr869,fr870,fr871,fr872,fr873,fr74],[0,79,86,7,55,72,48,62,56,62,115,43,3,48,5,48,3,5,23,43,72]⟩,⟨[fr852,fr853,fr0,fr535,fr171,fr669,fr3,fr688,fr671,fr173,fr175,fr672,fr674,fr90,fr69,fr441,fr735,fr676,fr26],[0,2,4,3,1,1,4,3,4,3,8,2,1,2,2,1,2,2,4]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr134,fr135,fr26,fr126],[24,123,820,22,404,24,148,404,39,48,124,21,324,12,112,296,6,24,428,246]⟩,⟨[fr251,fr535,fr238,fr171,fr383,fr939,fr385,fr673,fr674,fr387,fr917,fr63,fr942,fr151,fr994,fr995,fr996,fr693,fr997,fr26],[1,11,1,11,2,1,8,2,8,3,12,2,1,18,11,26,8,8,14,4]⟩,⟨[fr866,fr171,fr551,fr56,fr688,fr173,fr174,fr175,fr867,fr159,fr176,fr177,fr161,fr69,fr441,fr427,fr703,fr873,fr74,fr121],[2,16,5,4,2,2,1,8,10,6,3,3,6,2,1,2,4,6,2,4]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr412,fr569,fr1132,fr92,fr44,fr570,fr209,fr322,fr323,fr326,fr200,fr424,fr212,fr571,fr63,fr244,fr328,fr333,fr222],[4,1,1,2,8,1,1,2,4,4,6,4,1,2,4,1,2,7,2]⟩,⟨[fr412,fr569,fr358,fr44,fr570,fr209,fr322,fr323,fr326,fr200,fr424,fr327,fr571,fr63,fr244,fr328,fr333,fr207,fr222],[16,3,6,12,3,3,6,12,12,12,14,12,6,12,4,8,27,10,12]⟩,⟨[fr0,fr417,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr90,fr132,fr16,fr44,fr134,fr301,fr135,fr26,fr126],[18,14,87,538,13,254,18,97,254,24,36,79,222,9,63,194,8,7,18,286,174]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr284,fr687,fr0,fr1202,fr569,fr238,fr383,fr792,fr3,fr570,fr285,fr209,fr665,fr90,fr63,fr244,fr398,fr794,fr151,fr1203],[1,2,12,1,8,1,4,2,6,7,12,7,2,4,4,3,12,4,2,2]⟩,⟨[fr284,fr687,fr0,fr1202,fr569,fr238,fr792,fr3,fr570,fr285,fr209,fr665,fr90,fr63,fr244,fr794,fr1204,fr151,fr1205,fr667],[1,3,8,1,8,1,4,8,6,8,6,4,4,4,1,4,4,2,4,4]⟩,⟨[fr284,fr687,fr0,fr1202,fr569,fr238,fr792,fr3,fr570,fr285,fr209,fr665,fr90,fr63,fr244,fr301,fr794,fr1206,fr667,fr26],[1,3,8,1,8,1,4,12,6,8,6,4,4,4,1,3,4,4,4,5]⟩,⟨[fr852,fr853,fr0,fr535,fr171,fr669,fr3,fr688,fr671,fr173,fr175,fr674,fr90,fr69,fr151,fr675,fr1240,fr857,fr1241,fr703,fr676],[0,2,4,5,1,4,12,5,4,5,16,4,4,4,8,4,4,4,2,4,4]⟩,⟨[fr852,fr853,fr0,fr837,fr535,fr669,fr3,fr688,fr671,fr173,fr175,fr674,fr90,fr151,fr675,fr213,fr857,fr163,fr1221,fr676],[0,4,16,4,7,8,16,11,12,11,32,8,8,8,8,8,16,1,4,8]⟩,⟨[fr852,fr853,fr0,fr535,fr171,fr669,fr3,fr688,fr671,fr173,fr175,fr674,fr90,fr69,fr441,fr675,fr1241,fr888,fr676,fr26],[0,4,12,11,3,6,16,11,12,11,32,6,8,8,2,8,4,4,4,16]⟩,⟨[fr852,fr865,fr0,fr866,fr535,fr55,fr688,fr671,fr173,fr175,fr242,fr177,fr69,fr441,fr427,fr377,fr857,fr163,fr1243,fr873],[0,2,20,8,1,4,9,20,9,16,4,6,4,4,8,4,4,3,6,4]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr134,fr135,fr26,fr126],[24,123,820,22,404,24,148,404,39,48,124,21,324,12,112,296,6,24,428,246]⟩,⟨[fr1301,fr1302,fr3,fr1303,fr1304,fr671,fr173,fr97,fr674,fr90,fr1194,fr301,fr888,fr1305,fr1306,fr26],[1,2,4,1,2,4,1,11,4,4,6,2,19,4,2,2]⟩,⟨[fr404,fr736,fr742,fr737,fr90,fr621,fr622,fr209,fr210,fr241,fr1320,fr738,fr327,fr739,fr201,fr93,fr328,fr329,fr333,fr207],[36,0,9,2,12,4,1,1,2,4,4,20,4,2,6,4,8,8,25,10]⟩,⟨[fr852,fr853,fr0,fr837,fr535,fr669,fr3,fr688,fr671,fr173,fr175,fr674,fr90,fr69,fr441,fr301,fr857,fr735,fr676,fr26],[0,2,8,2,4,3,10,6,8,6,16,3,4,4,1,2,4,4,4,6]⟩]
private theorem frk17:FQ.allOk 20 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr64,fr67,fr52,fr346,fr347,fr54,fr68,fr63,fr44,fr348,fr349,fr350,fr351,fr59,fr69,fr352,fr353,fr93,fr354,fr355,fr74,fr121],[60,60,420,99,129,96,16,240,388,60,40,240,64,262,224,32,8,80,120,64,46,512]⟩,⟨[fr417,fr578,fr52,fr346,fr120,fr54,fr68,fr17,fr579,fr34,fr80,fr110,fr532,fr59,fr42,fr44,fr45,fr427,fr111,fr84,fr74,fr121],[80,15,39,20,20,56,4,104,15,15,14,64,20,60,10,28,20,40,4,20,28,60]⟩,⟨[fr289,fr67,fr171,fr358,fr359,fr89,fr91,fr63,fr44,fr360,fr361,fr158,fr362,fr98,fr52,fr363,fr364,fr93,fr365,fr366,fr207,fr222],[28,28,388,59,121,352,16,336,292,28,120,336,96,278,72,64,56,240,24,56,142,416]⟩,⟨[fr0,fr553,fr1,fr2,fr3,fr4,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,4,21,76,60,4,60,4,18,4,20,96,43,72,9,88,18,27,40,2,18]⟩,⟨[fr578,fr53,fr54,fr55,fr56,fr579,fr34,fr80,fr110,fr532,fr59,fr61,fr42,fr86,fr44,fr111,fr152,fr84],[1,4,32,12,8,1,1,6,8,4,8,4,2,8,12,4,39,4]⟩,⟨[fr48,fr50,fr17,fr51,fr52,fr53,fr85,fr54,fr55,fr68,fr56,fr57,fr58,fr59,fr40,fr61,fr62,fr86,fr63,fr87],[2,8,8,2,4,5,8,12,10,2,12,4,28,8,25,25,4,12,8,8]⟩,⟨[fr289,fr0,fr668,fr67,fr669,fr3,fr670,fr671,fr173,fr175,fr672,fr673,fr674,fr90,fr69,fr441,fr675,fr148,fr676,fr26],[1,4,3,1,1,4,3,4,3,8,2,1,1,1,2,1,2,4,2,4]⟩,⟨[fr687,fr569,fr691,fr664,fr692,fr187,fr693,fr694,fr695,fr696,fr697,fr698,fr699,fr700,fr46,fr701,fr702,fr703,fr704,fr126],[12,12,4,2,2,4,6,4,3,3,16,8,12,4,2,2,2,2,4,14]⟩,⟨[fr687,fr569,fr691,fr705,fr692,fr187,fr693,fr694,fr695,fr696,fr697,fr698,fr699,fr706,fr700,fr701,fr702,fr703,fr704,fr126],[12,12,4,4,2,4,6,4,3,3,16,8,12,2,4,2,4,2,4,14]⟩,⟨[fr289,fr113,fr0,fr668,fr67,fr669,fr3,fr670,fr671,fr173,fr175,fr674,fr90,fr69,fr441,fr301,fr707,fr708,fr675,fr676,fr26],[8,29,64,76,8,36,104,47,64,47,124,36,32,32,8,16,32,4,32,32,48]⟩,⟨[fr289,fr0,fr668,fr67,fr669,fr3,fr670,fr671,fr173,fr175,fr672,fr673,fr674,fr90,fr69,fr441,fr398,fr675,fr676],[1,4,3,1,1,4,3,4,3,8,2,1,1,1,2,1,4,2,2]⟩,⟨[fr578,fr724,fr3,fr579,fr34,fr147,fr41,fr42,fr615,fr844,fr693,fr845,fr846,fr847,fr848,fr849,fr850,fr403,fr152,fr851,fr702],[7,44,44,7,7,96,44,4,16,8,12,96,28,4,12,32,92,12,133,16,4]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr289,fr0,fr985,fr668,fr67,fr669,fr3,fr670,fr671,fr173,fr175,fr674,fr90,fr69,fr441,fr301,fr163,fr735,fr410,fr676,fr26],[2,20,2,11,2,6,20,13,20,13,32,6,8,8,4,6,5,8,4,8,10]⟩,⟨[fr578,fr52,fr3,fr998,fr968,fr224,fr999,fr39,fr41,fr90,fr17,fr526,fr69,fr1000,fr393,fr704,fr974,fr693,fr997,fr676],[9,10,2,1,1,8,22,1,8,1,2,3,2,9,14,2,8,8,12,2]⟩,⟨[fr289,fr0,fr668,fr375,fr670,fr1001,fr671,fr173,fr906,fr175,fr674,fr177,fr69,fr441,fr163,fr1002,fr1003,fr1004,fr704,fr187],[6,12,7,4,7,3,12,7,2,16,16,6,4,3,9,4,4,16,4,4]⟩,⟨[fr0,fr668,fr171,fr375,fr670,fr1001,fr671,fr173,fr906,fr175,fr673,fr674,fr90,fr17,fr177,fr69,fr151,fr1007,fr1008,fr997],[12,3,7,8,11,4,12,11,4,32,12,32,4,8,12,8,16,4,12,12]⟩,⟨[fr64,fr67,fr52,fr346,fr347,fr54,fr68,fr63,fr44,fr348,fr349,fr350,fr351,fr59,fr69,fr352,fr353,fr93,fr354,fr355,fr74,fr121],[60,60,420,99,129,96,16,240,388,60,40,240,64,262,224,32,8,80,120,64,46,512]⟩,⟨[fr0,fr544,fr52,fr356,fr5,fr579,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr395,fr47,fr26,fr126],[20,13,19,5,1,13,20,13,4,32,9,27,12,4,8,4,13,4,4,3,6]⟩,⟨[fr289,fr67,fr171,fr358,fr359,fr89,fr91,fr63,fr44,fr360,fr361,fr158,fr362,fr98,fr52,fr363,fr364,fr93,fr365,fr366,fr207,fr222],[28,28,388,59,121,352,16,336,292,28,120,336,96,278,72,64,56,240,24,56,142,416]⟩,⟨[fr0,fr553,fr1,fr2,fr3,fr4,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,4,21,76,60,4,60,4,18,4,20,96,43,72,9,88,18,27,40,2,18]⟩,⟨[fr391,fr412,fr415,fr20,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr414],[16,16,16,16,17,76,34,2,4,76,24,76,15,16,58,16,61,8,8,48,4]⟩,⟨[fr417,fr578,fr367,fr53,fr54,fr55,fr56,fr17,fr579,fr34,fr80,fr110,fr512,fr59,fr42,fr86,fr44,fr45,fr427,fr111,fr152,fr84],[80,7,16,32,480,100,90,88,7,7,86,88,5,138,18,46,172,11,40,60,563,36]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr0,fr553,fr1,fr2,fr3,fr4,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[18,4,21,76,60,4,60,4,18,4,20,96,43,72,9,88,18,27,40,2,18]⟩,⟨[fr48,fr50,fr17,fr51,fr52,fr53,fr85,fr54,fr55,fr68,fr56,fr57,fr58,fr59,fr40,fr61,fr62,fr86,fr63,fr87],[2,8,8,2,4,5,8,12,10,2,12,4,28,8,25,25,4,12,8,8]⟩,⟨[fr687,fr1207,fr0,fr724,fr3,fr579,fr33,fr34,fr35,fr110,fr545,fr41,fr90,fr42,fr590,fr44,fr45,fr301,fr1209,fr1210,fr1211,fr47],[272,38,48,18,60,50,48,50,12,96,6,114,86,36,35,24,6,76,62,7,56,24]⟩,⟨[fr1215,fr1218,fr0,fr544,fr578,fr3,fr579,fr33,fr34,fr35,fr110,fr41,fr90,fr44,fr45,fr301,fr1006,fr152,fr1219,fr1220,fr47],[0,2,20,8,1,4,9,20,9,2,16,16,4,4,4,8,4,3,6,12,4]⟩,⟨[fr1215,fr1218,fr544,fr52,fr724,fr3,fr579,fr33,fr34,fr35,fr110,fr90,fr44,fr301,fr403,fr1223,fr1237,fr1219,fr1238,fr1239,fr47],[0,32,72,248,12,32,72,32,72,5,256,64,8,16,54,4,52,15,49,28,64]⟩,⟨[fr0,fr40,fr123,fr2,fr4,fr308,fr128,fr129,fr10,fr309,fr11,fr12,fr131,fr132,fr16,fr44,fr134,fr301,fr310,fr135,fr26],[4,28,7,100,2,7,4,18,44,28,30,3,14,2,12,36,1,14,14,4,50]⟩,⟨[fr289,fr0,fr171,fr383,fr1275,fr1276,fr938,fr939,fr483,fr673,fr63,fr942,fr301,fr1277,fr1278,fr1279,fr1179,fr1182,fr1280,fr702,fr26],[2,12,156,4,26,1,6,2,104,50,4,3,20,46,6,22,8,10,6,46,24]⟩,⟨[fr289,fr0,fr171,fr383,fr1275,fr1276,fr938,fr939,fr483,fr63,fr942,fr301,fr1277,fr1295,fr1296,fr1297,fr1179,fr1182,fr1280,fr702,fr26],[2,12,156,4,26,1,56,2,104,4,3,70,96,44,72,50,8,10,56,96,74]⟩]
private theorem frk18:FQ.allOk 21 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr10,fr709,fr710,fr711,fr712,fr713,fr714,fr715,fr716,fr717],[11,12,4,8,1,1,4,4,4,8]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩,⟨[fr1406,fr1407,fr1172,fr208,fr90,fr1408,fr1409,fr1410,fr1411],[1,1,1,1,4,0,1,4,2]⟩,⟨[fr1391,fr56,fr1392,fr1394,fr1395,fr1396,fr992,fr1503],[1,1,1,1,4,0,4,4]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩,⟨[fr1391,fr56,fr1392,fr1394,fr1395,fr1396,fr992,fr1503],[1,1,1,1,4,0,4,4]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩,⟨[fr1391,fr56,fr1392,fr1394,fr1395,fr1396,fr992,fr1503],[1,1,1,1,4,0,4,4]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩,⟨[fr1391,fr56,fr1392,fr1394,fr1395,fr1396,fr992,fr1503],[1,1,1,1,4,0,4,4]⟩,⟨[fr1391,fr56,fr1392,fr1393,fr1394,fr1395,fr1396,fr410],[1,1,1,4,1,4,0,4]⟩]
private theorem frk19:FQ.allOk 10 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr675,fr732,fr26],[2,5,18,14,2,5,14,9,1,12,9,24,2,6,6,4,6,2,2,2,6,6,6]⟩,⟨[fr677,fr678,fr0,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr683,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr735,fr676,fr26],[2,5,12,14,2,5,14,9,1,12,9,24,2,6,6,4,6,2,2,2,6,6,6]⟩,⟨[fr144,fr0,fr145,fr27,fr67,fr123,fr137,fr2,fr4,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr146,fr26,fr126],[28,72,112,112,28,154,112,582,1,72,128,302,211,54,280,92,132,256,18,72,112,529,308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr0,fr170,fr27,fr137,fr671,fr173,fr906,fr641,fr907,fr673,fr674,fr177,fr908,fr69,fr441,fr301,fr935,fr936,fr393,fr182,fr26],[4,2,2,2,4,4,3,12,4,6,10,3,2,6,1,20,13,4,20,2,28]⟩,⟨[fr103,fr966,fr85,fr724,fr3,fr967,fr968,fr969,fr41,fr90,fr526,fr69,fr301,fr152,fr970,fr971,fr972,fr973,fr397,fr974,fr693,fr676,fr26],[1,1,1,3,10,13,2,16,32,4,6,4,3,8,24,1,26,11,52,16,16,4,5]⟩,⟨[fr0,fr400,fr52,fr367,fr401,fr3,fr580,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr41,fr90,fr42,fr149,fr44,fr45,fr301,fr313,fr731],[12,7,11,4,2,8,2,7,12,7,2,16,4,8,16,4,6,4,4,4,16,4,24]⟩,⟨[fr0,fr400,fr367,fr3,fr580,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr41,fr90,fr42,fr149,fr44,fr45,fr301,fr313,fr307,fr26],[12,7,4,6,3,7,12,7,2,16,8,12,2,13,2,6,6,4,5,6,6,21,14]⟩,⟨[fr0,fr454,fr52,fr123,fr344,fr20,fr557,fr345,fr33,fr34,fr35,fr58,fr39,fr41,fr42,fr43,fr44,fr45,fr125,fr47,fr26,fr126],[8,2,52,8,8,24,2,1,8,2,4,20,24,3,6,2,8,1,2,4,22,30]⟩,⟨[fr550,fr392,fr20,fr171,fr79,fr551,fr56,fr44,fr568,fr173,fr174,fr175,fr159,fr176,fr177,fr161,fr69,fr427,fr178,fr443,fr74,fr121],[2,2,2,10,2,2,2,8,2,2,1,8,4,6,1,2,2,1,2,2,3,4]⟩,⟨[fr0,fr454,fr52,fr367,fr123,fr344,fr20,fr580,fr557,fr33,fr34,fr35,fr58,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr313,fr26,fr126],[48,12,204,16,29,31,76,4,12,48,12,8,64,16,74,24,8,16,12,20,8,86,112]⟩,⟨[fr0,fr1052,fr40,fr123,fr1053,fr2,fr20,fr27,fr572,fr7,fr8,fr9,fr21,fr316,fr22,fr11,fr13,fr15,fr16,fr17,fr25,fr301,fr26,fr126],[32,8,124,17,31,64,64,76,8,32,8,16,64,8,6,50,16,16,4,32,10,8,58,96]⟩,⟨[fr0,fr454,fr52,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr313,fr26,fr126],[12,7,55,4,11,9,5,7,12,7,2,16,16,20,13,6,10,4,7,17,10,11,12]⟩,⟨[fr65,fr428,fr581,fr27,fr346,fr54,fr17,fr582,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr44,fr45,fr427,fr111,fr774,fr703,fr74,fr121],[172,172,90,172,35,536,376,90,90,118,376,118,102,207,70,86,236,51,16,16,32,204,258,70]⟩,⟨[fr289,fr65,fr550,fr170,fr27,fr67,fr89,fr44,fr568,fr173,fr174,fr175,fr867,fr159,fr379,fr176,fr242,fr177,fr161,fr69,fr441,fr376,fr542,fr1054],[126,486,246,486,486,126,1116,211,246,246,267,996,28,119,255,717,148,243,17,24,7,12,52,255]⟩,⟨[fr289,fr65,fr170,fr567,fr27,fr67,fr89,fr568,fr173,fr174,fr175,fr159,fr379,fr176,fr242,fr177,fr69,fr441,fr542,fr788,fr1058,fr1059,fr1060,fr74],[7,12,24,6,24,4,24,6,6,6,24,1,6,18,6,6,12,2,12,4,2,1,12,12]⟩,⟨[fr65,fr428,fr581,fr27,fr346,fr54,fr582,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr86,fr427,fr111,fr774,fr1061,fr1062,fr74,fr121],[156,156,86,156,117,696,86,86,142,376,142,110,85,234,78,110,298,32,64,259,376,908,234]⟩,⟨[fr103,fr416,fr581,fr54,fr582,fr34,fr80,fr110,fr532,fr59,fr82,fr61,fr42,fr111,fr888,fr1065,fr1070,fr1071,fr1072,fr1073,fr1074,fr1068,fr1075,fr74],[315,1020,984,5208,984,984,1134,4104,1260,1785,966,2226,798,168,116,1032,1140,576,312,1194,651,1596,452,336]⟩,⟨[fr289,fr550,fr170,fr27,fr375,fr568,fr173,fr174,fr175,fr176,fr177,fr441,fr427,fr1076,fr1077,fr1078,fr1079,fr1080,fr1081,fr1082,fr31,fr1083,fr1084],[576,1224,2940,2940,588,1224,1224,294,4896,2352,882,600,1860,3366,4326,2544,436,196,2553,2754,1236,1377,1224]⟩,⟨[fr289,fr65,fr567,fr27,fr67,fr171,fr375,fr568,fr173,fr174,fr175,fr867,fr159,fr176,fr177,fr161,fr788,fr1076,fr1077,fr1079,fr1080,fr1085,fr1084],[147,228,84,252,171,105,84,84,84,42,336,168,315,336,126,42,188,24,24,7,7,252,20]⟩,⟨[fr289,fr170,fr567,fr171,fr375,fr89,fr568,fr173,fr174,fr175,fr176,fr177,fr441,fr376,fr542,fr788,fr1086,fr1087,fr1088,fr1059,fr31,fr1083,fr1089,fr1084],[5400,10692,237,3261,240,960,237,237,240,720,480,240,156,120,120,200,564,348,5346,4146,4452,480,420,464]⟩,⟨[fr612,fr581,fr367,fr54,fr582,fr34,fr80,fr110,fr59,fr61,fr86,fr888,fr1065,fr1070,fr1072,fr1090,fr1091,fr1062,fr1092,fr1093,fr1094,fr1074,fr1075],[51,27,102,1224,78,78,204,102,204,1632,102,450,1656,1868,520,363,1089,1554,363,102,153,51,552]⟩,⟨[fr103,fr581,fr582,fr34,fr80,fr110,fr59,fr86,fr111,fr888,fr1065,fr1070,fr1072,fr1109,fr1090,fr1091,fr1095,fr1062,fr1092,fr1111,fr1110,fr1112,fr1069,fr1075],[2295,2100,2100,2100,1224,7956,13005,1836,918,18476,41760,22734,2202,663,11868,41418,15912,27276,1362,1224,1836,4284,7038,20312]⟩,⟨[fr289,fr550,fr170,fr567,fr27,fr67,fr171,fr375,fr568,fr173,fr174,fr175,fr867,fr159,fr176,fr177,fr161,fr788,fr1076,fr1080,fr1115,fr1119,fr1082,fr1058],[19,4,36,8,36,27,8,12,12,12,6,48,24,3,48,18,10,24,12,3,10,36,24,61]⟩,⟨[fr289,fr550,fr170,fr567,fr27,fr171,fr375,fr568,fr173,fr174,fr175,fr867,fr176,fr242,fr177,fr441,fr427,fr1120,fr1078,fr1121,fr31,fr1084,fr74,fr121],[33,27,108,36,108,531,36,63,63,18,252,72,144,573,54,39,219,322,108,179,30,84,129,72]⟩,⟨[fr103,fr581,fr367,fr54,fr582,fr34,fr80,fr110,fr532,fr59,fr82,fr61,fr242,fr42,fr86,fr888,fr1063,fr1065,fr1071,fr1122,fr1062,fr1074,fr1068,fr1075],[33,84,12,168,84,84,48,336,144,63,42,174,387,60,24,112,72,468,120,117,288,396,120,88]⟩,⟨[fr289,fr170,fr567,fr27,fr67,fr171,fr375,fr568,fr173,fr174,fr175,fr867,fr176,fr242,fr177,fr161,fr441,fr1077,fr1123,fr1058,fr1089,fr1084,fr121],[22,72,24,72,40,50,24,24,24,12,96,46,96,26,36,11,20,72,60,174,1,32,48]⟩,⟨[fr65,fr612,fr428,fr581,fr27,fr52,fr367,fr346,fr54,fr582,fr34,fr80,fr110,fr532,fr82,fr242,fr42,fr45,fr427,fr888,fr1124,fr931,fr1075,fr74],[102,24,102,18,102,366,18,144,96,42,42,33,168,36,24,330,51,48,51,58,288,18,214,321]⟩,⟨[fr289,fr65,fr550,fr170,fr567,fr27,fr375,fr89,fr568,fr173,fr174,fr175,fr867,fr176,fr177,fr69,fr441,fr427,fr376,fr788,fr1059,fr31,fr1128,fr74],[686,630,36,630,168,630,258,576,204,204,201,888,1388,744,315,402,12,2303,72,324,686,408,508,957]⟩,⟨[fr289,fr65,fr170,fr567,fr27,fr375,fr89,fr44,fr568,fr173,fr174,fr175,fr867,fr176,fr242,fr177,fr69,fr441,fr427,fr376,fr788,fr1059,fr335,fr74],[140,210,210,68,210,86,192,48,68,68,67,296,124,248,250,105,134,8,409,24,92,140,126,323]⟩,⟨[fr289,fr65,fr170,fr567,fr27,fr67,fr171,fr375,fr89,fr568,fr173,fr174,fr175,fr867,fr159,fr379,fr176,fr177,fr69,fr441,fr542,fr1082,fr1131,fr74],[32,84,84,36,84,83,28,12,96,36,36,30,144,32,36,24,120,42,220,8,8,80,51,28]⟩,⟨[fr289,fr65,fr550,fr170,fr567,fr27,fr67,fr171,fr375,fr346,fr44,fr568,fr173,fr174,fr175,fr159,fr176,fr177,fr161,fr69,fr543,fr74,fr121],[9,42,3,42,11,42,9,39,14,3,44,14,14,7,56,20,53,21,10,14,28,34,6]⟩]
private theorem frk20:FQ.allOk 23 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr743,fr90,fr744,fr242,fr745,fr746],[1,1,1,1,1,2]⟩]
private theorem frk21:FQ.allOk 5 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr10,fr749,fr750,fr751,fr327,fr752,fr753,fr754,fr755,fr55,fr508,fr756,fr608],[16,0,1,3,6,1,1,3,1,9,1,4,7]⟩,⟨[fr1288,fr1289,fr711,fr1290,fr713,fr1291,fr1292,fr715,fr168,fr608,fr1293],[1,4,8,1,1,4,11,4,11,8,4]⟩,⟨[fr92,fr1467,fr1468,fr1469,fr1470,fr1471],[1,4,2,1,1,4]⟩,⟨[fr1288,fr5,fr1290,fr1262,fr1263,fr1633,fr1634,fr1635,fr1636],[1,1,1,4,1,4,0,4,4]⟩,⟨[fr1407,fr208,fr1726,fr1408,fr1409,fr508,fr1727,fr745,fr1728,fr393,fr1729],[2,4,3,1,0,6,6,12,2,3,3]⟩,⟨[fr1738,fr1739,fr1740,fr178,fr393,fr1173,fr1741,fr1742,fr270],[1,1,2,2,2,4,4,1,2]⟩]
private theorem frk22:FQ.allOk 11 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr136,fr0,fr896,fr897,fr898,fr899,fr137,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr29,fr11,fr14,fr90,fr15,fr30,fr17,fr25,fr18,fr902,fr903,fr26],[24,268,27,150,237,150,24,150,174,128,348,264,268,264,209,236,51,828,351,209,118,418,67,16,804,150,418]⟩,⟨[fr136,fr0,fr896,fr897,fr898,fr899,fr137,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr28,fr29,fr11,fr90,fr15,fr30,fr17,fr25,fr18,fr951,fr903,fr26],[24,268,27,150,237,150,24,150,174,128,348,264,268,264,209,804,236,51,351,209,118,418,67,16,828,150,418]⟩,⟨[fr136,fr0,fr896,fr897,fr898,fr899,fr137,fr123,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr29,fr14,fr90,fr15,fr30,fr17,fr25,fr18,fr902,fr903,fr26],[29,236,5,126,212,126,29,17,126,155,64,276,217,236,217,147,152,686,320,181,76,294,59,8,640,126,362]⟩,⟨[fr136,fr0,fr896,fr897,fr898,fr899,fr137,fr123,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr28,fr29,fr90,fr15,fr30,fr17,fr25,fr18,fr951,fr903,fr26],[29,236,5,126,212,126,29,17,126,155,64,276,217,236,217,147,640,152,320,181,76,294,59,8,686,126,362]⟩,⟨[fr136,fr0,fr896,fr897,fr898,fr899,fr137,fr123,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr29,fr14,fr90,fr15,fr30,fr17,fr25,fr18,fr902,fr903,fr26],[29,236,5,126,212,126,29,17,126,155,64,276,217,236,217,147,152,686,320,181,76,294,59,8,640,126,362]⟩,⟨[fr136,fr0,fr897,fr898,fr899,fr137,fr123,fr900,fr139,fr2,fr3,fr901,fr7,fr8,fr9,fr28,fr29,fr90,fr15,fr30,fr17,fr25,fr18,fr151,fr951,fr903,fr26],[24,236,126,222,126,24,12,126,165,64,306,222,236,222,157,660,172,330,181,86,314,59,8,30,711,126,362]⟩,⟨[fr136,fr0,fr897,fr898,fr899,fr137,fr900,fr139,fr2,fr3,fr901,fr1558,fr8,fr9,fr28,fr316,fr29,fr11,fr13,fr14,fr90,fr15,fr30,fr17,fr504,fr505,fr1173,fr903,fr26],[55,118,44,66,44,11,44,30,60,60,66,22,66,51,264,72,28,61,15,265,26,81,14,102,0,23,118,44,44]⟩]
private theorem frk23:FQ.allOk 27 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr0,fr437,fr922,fr107,fr108,fr457,fr2,fr3,fr923,fr7,fr8,fr9,fr277,fr14,fr90,fr15,fr17,fr25,fr18,fr924,fr151,fr142,fr925,fr319,fr439],[36,26,34,26,26,37,64,74,34,2,34,21,108,109,34,31,62,9,8,20,10,124,34,6,26]⟩,⟨[fr0,fr437,fr922,fr107,fr108,fr2,fr3,fr923,fr7,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr926,fr151,fr142,fr925,fr916,fr439],[64,44,51,44,44,96,56,51,8,51,34,152,112,128,54,108,16,12,28,20,101,56,40,44]⟩,⟨[fr103,fr0,fr904,fr105,fr106,fr107,fr85,fr108,fr54,fr560,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr150,fr152,fr929,fr503,fr112,fr26],[2,8,6,8,1,8,2,8,32,7,7,8,24,16,12,8,16,2,22,4,27,8,16,8,10]⟩,⟨[fr0,fr930,fr105,fr107,fr108,fr401,fr3,fr560,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr43,fr44,fr45,fr301,fr704,fr931,fr932,fr112],[36,46,18,18,18,21,42,46,36,46,27,108,36,111,54,27,18,54,9,14,6,34,40,18]⟩,⟨[fr0,fr437,fr922,fr107,fr108,fr457,fr2,fr3,fr923,fr8,fr9,fr277,fr11,fr14,fr15,fr17,fr25,fr18,fr142,fr1042,fr925,fr928,fr439],[8,8,7,8,8,6,32,12,7,7,8,24,8,22,8,16,2,4,47,10,12,4,8]⟩,⟨[fr0,fr437,fr922,fr107,fr108,fr457,fr2,fr3,fr923,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr16,fr17,fr25,fr18,fr142,fr925,fr342,fr439,fr26],[24,24,21,24,24,18,96,36,21,18,21,16,72,6,2,30,30,48,6,12,111,6,16,24,60]⟩,⟨[fr0,fr105,fr106,fr107,fr1,fr108,fr3,fr5,fr20,fr560,fr33,fr34,fr35,fr36,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr187,fr112],[4,2,4,2,4,2,8,8,12,4,4,4,3,12,4,6,1,14,3,2,6,1,2,2]⟩,⟨[fr455,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr585,fr112],[6,4,3,4,6,6,1,6,6,7,24,6,11,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr107,fr53,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr589,fr112],[6,4,4,3,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr106,fr107,fr53,fr108,fr54,fr55,fr56,fr20,fr560,fr34,fr80,fr36,fr59,fr61,fr42,fr83,fr86,fr44,fr111,fr584,fr152,fr112],[2,4,1,4,6,4,32,12,10,8,3,3,10,16,14,10,2,4,4,20,4,8,41,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr427,fr591,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,7,18,2,5,3,6,14,4,10,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr588,fr112],[6,4,4,3,4,6,6,1,6,6,24,6,7,18,2,5,3,14,4,4,7,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr584,fr592,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr593,fr112],[6,4,4,3,4,6,6,1,6,6,7,6,7,18,2,5,3,14,4,4,24,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr83,fr44,fr427,fr584,fr599,fr1164,fr112],[153,84,84,81,84,126,162,21,9,18,153,153,196,630,117,246,347,168,420,111,219,28,18,84]⟩,⟨[fr636,fr170,fr637,fr27,fr137,fr89,fr638,fr17,fr639,fr640,fr173,fr641,fr176,fr242,fr161,fr262,fr69,fr320,fr642,fr399,fr643,fr644,fr645,fr182],[16,24,1,24,24,36,6,4,7,17,17,68,13,16,56,19,8,16,14,8,36,7,8,24]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr647,fr112],[6,4,4,3,4,6,6,1,6,7,24,6,7,18,2,5,3,14,4,4,6,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr42,fr83,fr86,fr44,fr427,fr584,fr648,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,2,5,3,14,4,4,18,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr427,fr584,fr397,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,4,4,14,4]⟩,⟨[fr455,fr105,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr654,fr112],[6,4,3,4,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4,4]⟩,⟨[fr455,fr105,fr106,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr515,fr112],[2,4,2,4,3,4,6,6,1,4,4,4,3,16,2,3,14,2,1,7,6,6,8,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr55,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr590,fr44,fr427,fr111,fr206,fr112],[2,2,2,3,2,6,4,2,2,2,6,10,6,8,6,1,3,1,14,12,1,2,16,2]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr646,fr112],[6,4,4,3,4,6,6,1,6,7,24,6,7,18,2,5,3,14,4,4,6,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr86,fr44,fr427,fr584,fr653,fr112],[6,4,4,3,4,6,6,1,6,6,7,24,6,7,18,2,3,14,4,4,5,4]⟩,⟨[fr455,fr105,fr107,fr53,fr108,fr54,fr55,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr40,fr61,fr42,fr83,fr86,fr44,fr111,fr657,fr112],[2,4,4,5,4,32,10,8,4,2,2,8,12,40,10,1,7,2,2,6,16,4,36,4]⟩,⟨[fr105,fr107,fr53,fr108,fr54,fr55,fr68,fr56,fr20,fr560,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr111,fr658,fr112],[32,32,27,32,74,54,7,8,4,46,46,61,188,82,111,138,16,41,23,122,30,4,46,32]⟩,⟨[fr0,fr930,fr105,fr106,fr107,fr123,fr108,fr401,fr560,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr43,fr149,fr44,fr45,fr301,fr1249,fr307,fr112,fr26],[16,6,8,7,8,3,8,3,13,16,13,2,36,4,2,18,2,6,12,4,2,8,17,8,22]⟩,⟨[fr122,fr0,fr1506,fr78,fr79,fr115,fr457,fr2,fr3,fr1507,fr129,fr21,fr1508,fr309,fr131,fr14,fr90,fr132,fr431,fr44,fr506,fr507,fr213,fr1509,fr1510,fr117,fr26],[55,106,44,44,11,44,18,36,36,22,57,264,181,52,9,247,20,75,26,114,0,269,370,264,85,44,44]⟩,⟨[fr677,fr0,fr1511,fr1512,fr107,fr85,fr108,fr1513,fr1270,fr173,fr906,fr683,fr674,fr90,fr908,fr69,fr539,fr540,fr213,fr1183,fr1514,fr615,fr1515,fr1516,fr1517,fr1518],[17,16,8,1,8,5,8,1,4,1,12,35,12,5,12,24,0,40,66,50,1,16,4,4,6,8]⟩,⟨[fr122,fr0,fr1506,fr78,fr115,fr457,fr2,fr3,fr1507,fr129,fr1508,fr11,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr1519,fr213,fr1509,fr584,fr1520,fr1521,fr117,fr26],[42,90,42,42,42,6,12,12,21,60,72,234,3,65,3,58,120,0,240,42,321,231,72,20,21,42,64]⟩,⟨[fr122,fr0,fr1506,fr78,fr115,fr457,fr2,fr3,fr1507,fr129,fr1508,fr131,fr14,fr90,fr44,fr506,fr507,fr1522,fr1523,fr213,fr1509,fr584,fr1524,fr1525,fr1521,fr117,fr26],[1044,990,462,462,462,66,132,132,231,22,792,33,77,33,1320,0,2640,702,858,3531,2541,792,1276,582,231,462,2088]⟩,⟨[fr122,fr0,fr1506,fr78,fr115,fr457,fr2,fr3,fr129,fr1508,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr1522,fr1526,fr213,fr1509,fr584,fr1520,fr1525,fr1521,fr117,fr26],[738,990,462,462,462,66,132,132,660,792,33,715,33,638,1320,0,2640,90,231,3531,2541,792,220,276,231,462,1256]⟩]
private theorem frk24:FQ.allOk 25 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr0,fr976,fr89,fr977,fr978,fr979,fr980,fr981,fr982,fr983,fr984,fr410],[4,1,5,2,1,4,1,8,2,4,2,4]⟩,⟨[fr88,fr90,fr92,fr201,fr623,fr328,fr835,fr1153,fr1154,fr608,fr1155,fr1156],[1,2,2,1,4,3,2,2,1,4,2,1]⟩,⟨[fr760,fr1307,fr89,fr1308,fr978,fr980,fr1309,fr1310,fr1311,fr1312,fr1313,fr1314,fr1315],[7,8,20,4,1,1,4,16,8,8,8,4,4]⟩]
private theorem frk25:FQ.allOk 14 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr136,fr0,fr897,fr898,fr899,fr137,fr138,fr900,fr139,fr2,fr3,fr1011,fr901,fr7,fr8,fr9,fr28,fr316,fr29,fr11,fr14,fr15,fr17,fr25,fr1012,fr18,fr148,fr903,fr26],[56,126,36,84,36,56,30,36,14,144,86,29,84,126,84,51,228,86,116,84,177,81,102,53,58,18,304,36,248]⟩]
private theorem frk26:FQ.allOk 28 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr0,fr1051,fr428,fr27,fr52,fr137,fr356,fr562,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr291,fr146,fr26,fr126],[8,4,2,2,4,2,2,4,8,4,1,8,2,6,5,2,2,2,3,2,2,1,4]⟩,⟨[fr103,fr416,fr1055,fr105,fr418,fr107,fr85,fr367,fr346,fr54,fr562,fr34,fr80,fr110,fr532,fr61,fr42,fr86,fr44,fr45,fr111,fr1056,fr1057,fr74,fr121],[108,412,8,412,128,412,117,148,190,128,136,136,90,560,264,338,206,212,180,66,16,535,544,640,380]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr367,fr54,fr562,fr34,fr80,fr110,fr532,fr59,fr61,fr42,fr45,fr427,fr111,fr774,fr888,fr1063,fr1064,fr1062,fr74,fr121],[1662,4164,2502,826,2502,898,768,826,826,545,3400,1662,994,3208,1251,67,7269,96,58,1394,105,1662,76,6313,1662]⟩,⟨[fr103,fr105,fr418,fr107,fr52,fr367,fr54,fr562,fr34,fr80,fr110,fr532,fr59,fr82,fr61,fr42,fr774,fr888,fr1063,fr1065,fr1066,fr1067,fr1062,fr1068,fr1069],[60,38,53,38,93,14,228,53,53,64,212,128,121,57,227,78,32,60,15,228,228,72,92,118,25]⟩,⟨[fr1055,fr105,fr107,fr54,fr562,fr34,fr80,fr110,fr59,fr42,fr86,fr111,fr888,fr1065,fr1070,fr1072,fr1091,fr1095,fr1062,fr1096,fr1097,fr1098,fr1074,fr1069,fr1075],[600,306,468,5568,600,600,1104,2688,1254,2160,72,736,96,1008,2040,768,120,588,264,81,448,816,57,6,672]⟩,⟨[fr103,fr416,fr1055,fr418,fr85,fr52,fr367,fr562,fr34,fr80,fr110,fr532,fr59,fr82,fr888,fr1065,fr1066,fr1072,fr1109,fr1096,fr1097,fr1110,fr654,fr1069,fr1075],[735,9108,126,3297,6768,4935,3192,3423,3423,1680,13608,3444,10521,2688,7404,888,972,322,301,5040,84,2520,10080,1554,852]⟩,⟨[fr416,fr105,fr418,fr107,fr85,fr52,fr562,fr34,fr110,fr532,fr82,fr86,fr774,fr888,fr1065,fr1072,fr1090,fr1095,fr1111,fr1097,fr599,fr1074,fr1113,fr1069],[72,336,275,336,177,2318,275,275,1000,364,200,882,200,400,364,409,82,264,1000,100,200,1600,216,150]⟩,⟨[fr0,fr404,fr405,fr558,fr27,fr1,fr137,fr2,fr3,fr5,fr559,fr7,fr8,fr9,fr10,fr11,fr12,fr14,fr15,fr16,fr17,fr25,fr18,fr406],[264,172,172,56,172,172,172,320,344,344,56,264,56,126,608,212,803,700,218,126,252,109,40,172]⟩,⟨[fr0,fr417,fr428,fr418,fr27,fr137,fr54,fr561,fr17,fr562,fr33,fr34,fr35,fr110,fr39,fr40,fr41,fr42,fr44,fr45,fr150,fr398,fr146],[828,1884,678,812,678,678,812,50,2484,812,828,812,403,2484,692,942,2156,753,806,678,64,1206,678]⟩,⟨[fr416,fr417,fr105,fr418,fr107,fr367,fr53,fr116,fr54,fr55,fr562,fr34,fr80,fr36,fr419,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr45,fr74],[116,116,116,88,116,24,52,40,88,184,64,64,70,256,12,72,14,133,22,290,58,36,140,29,24]⟩,⟨[fr417,fr428,fr418,fr27,fr53,fr137,fr120,fr54,fr68,fr56,fr17,fr562,fr34,fr80,fr110,fr59,fr42,fr86,fr44,fr45,fr427,fr111,fr146,fr121],[672,194,126,194,28,194,338,746,31,732,1926,126,126,167,574,909,97,52,334,168,239,70,194,620]⟩,⟨[fr0,fr417,fr428,fr418,fr27,fr123,fr137,fr17,fr562,fr33,fr34,fr35,fr110,fr39,fr41,fr90,fr42,fr44,fr45,fr301,fr307,fr146,fr26,fr126],[4,4,2,3,2,2,2,8,3,4,3,1,8,2,6,4,3,2,2,1,7,2,7,4]⟩,⟨[fr0,fr404,fr445,fr138,fr123,fr2,fr4,fr27,fr446,fr572,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr15,fr17,fr25,fr448,fr18,fr1138,fr26],[1372,11644,3492,2612,5501,13808,1056,12888,1295,3492,1372,3492,2882,12888,5180,5722,1284,686,5764,3254,2590,292,4206,3982]⟩,⟨[fr0,fr404,fr445,fr138,fr123,fr2,fr4,fr446,fr572,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr90,fr15,fr17,fr25,fr301,fr448,fr143,fr26,fr126],[44,164,75,36,71,48,8,25,43,44,43,18,128,16,100,46,124,22,36,52,132,50,251,158,92]⟩,⟨[fr416,fr583,fr105,fr107,fr53,fr54,fr55,fr56,fr562,fr34,fr80,fr36,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr86,fr44,fr427],[16,10,16,16,9,32,18,8,10,10,12,40,8,6,7,8,37,8,4,4,24,2]⟩,⟨[fr612,fr53,fr79,fr54,fr55,fr68,fr1149,fr582,fr34,fr613,fr110,fr59,fr61,fr614,fr69,fr427,fr615,fr307,fr1150,fr1151,fr1152,fr584,fr619],[28,9,20,30,18,5,5,28,28,40,92,57,84,30,42,19,80,8,20,10,38,20,20]⟩,⟨[fr1157,fr170,fr27,fr53,fr55,fr568,fr1158,fr173,fr174,fr641,fr159,fr1159,fr262,fr69,fr427,fr1160,fr399,fr1161,fr1162,fr1163,fr584],[24,60,60,27,54,24,15,24,20,60,6,30,96,60,12,8,20,96,36,30,36]⟩,⟨[fr583,fr105,fr107,fr53,fr54,fr55,fr68,fr562,fr34,fr80,fr36,fr38,fr59,fr61,fr42,fr83,fr86,fr44,fr427,fr584,fr649],[6,4,4,3,6,6,1,6,6,7,24,6,7,18,2,5,3,14,4,4,4]⟩,⟨[fr122,fr0,fr445,fr79,fr123,fr2,fr572,fr140,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr30,fr16,fr17,fr141,fr18,fr19,fr26,fr126],[16,66,8,16,25,276,8,16,66,8,100,264,215,122,1,154,66,32,3,200,32,34,66,152,16]⟩,⟨[fr136,fr678,fr789,fr0,fr558,fr137,fr139,fr2,fr3,fr559,fr7,fr8,fr9,fr28,fr29,fr13,fr14,fr90,fr15,fr17,fr301,fr18,fr515,fr19],[3,12,3,2,2,3,5,20,12,2,2,2,4,8,29,1,8,5,2,8,6,2,29,2]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr401,fr3,fr582,fr487,fr33,fr34,fr35,fr36,fr39,fr147,fr41,fr17,fr42,fr44,fr45,fr141,fr148,fr47,fr26],[8,24,10,8,8,2,10,18,3,24,18,6,48,12,10,53,12,18,12,3,6,40,12,12]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr641,fr907,fr673,fr90,fr908,fr69,fr441,fr301,fr855,fr1248,fr675,fr393,fr182,fr26],[4,3,2,1,2,2,4,4,4,12,4,3,3,2,6,1,2,14,6,6,8,2,4]⟩,⟨[fr0,fr445,fr40,fr123,fr139,fr2,fr3,fr446,fr572,fr952,fr7,fr8,fr9,fr28,fr29,fr11,fr13,fr15,fr17,fr25,fr301,fr448,fr18,fr152,fr26],[40,33,33,24,26,224,104,50,33,136,40,33,44,104,200,92,32,20,88,44,44,100,12,56,132]⟩,⟨[fr0,fr445,fr138,fr139,fr2,fr3,fr4,fr5,fr446,fr572,fr952,fr7,fr8,fr9,fr28,fr29,fr11,fr15,fr17,fr25,fr301,fr448,fr18,fr307,fr142],[34,99,218,126,1388,608,42,104,178,99,494,34,99,251,504,712,422,17,502,132,528,356,142,172,1185]⟩,⟨[fr0,fr445,fr138,fr123,fr139,fr2,fr3,fr446,fr572,fr952,fr8,fr9,fr28,fr29,fr11,fr573,fr90,fr15,fr17,fr25,fr301,fr448,fr18,fr1253,fr26],[86,48,46,59,33,208,56,54,48,170,48,49,132,216,200,122,76,43,98,64,280,108,26,86,148]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr52,fr367,fr3,fr953,fr582,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr90,fr42,fr44,fr45,fr448,fr148,fr26],[1,12,4,3,1,8,4,2,1,7,12,7,2,16,4,3,15,1,6,4,3,2,16,12]⟩,⟨[fr75,fr733,fr0,fr581,fr367,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr41,fr42,fr44,fr45,fr301,fr448,fr584,fr508,fr26],[2,5,12,12,4,4,12,2,7,1,12,7,2,16,18,6,4,3,4,4,8,4,8]⟩,⟨[fr75,fr733,fr0,fr581,fr367,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr90,fr42,fr44,fr45,fr448,fr584,fr403,fr1269,fr26],[8,12,48,48,16,16,8,36,4,80,36,1,64,16,3,16,28,16,32,14,32,16]⟩,⟨[fr75,fr0,fr581,fr3,fr582,fr954,fr487,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr44,fr45,fr151,fr657,fr1274,fr187,fr47],[2,8,6,4,6,1,4,8,6,2,16,6,20,4,6,4,1,4,22,8,4,4]⟩,⟨[fr75,fr0,fr486,fr581,fr52,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr44,fr45,fr151,fr1294,fr503,fr187,fr47],[4,16,2,7,49,8,6,9,2,4,9,4,32,24,26,8,8,2,4,12,14,4,8]⟩,⟨[fr75,fr733,fr0,fr581,fr367,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr41,fr90,fr42,fr45,fr301,fr448,fr584,fr397,fr26],[2,5,12,12,4,4,12,2,7,1,12,7,2,16,18,4,6,3,4,4,8,4,8]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr52,fr367,fr401,fr3,fr953,fr582,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr44,fr45,fr448,fr151,fr398],[1,12,1,6,1,2,4,3,8,1,7,12,7,2,16,4,18,4,6,4,3,2,2,12]⟩]
private theorem frk27:FQ.allOk 24 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr67,fr52,fr54,fr524,fr525,fr226,fr542,fr788,fr1099,fr1076,fr1077,fr1100,fr1101,fr1102,fr1103,fr1104,fr1105,fr971,fr1106,fr931,fr1107,fr1108,fr74],[54,738,1872,312,468,13,432,432,36,72,72,432,432,1836,13,156,468,1836,972,468,702,432,468]⟩,⟨[fr289,fr65,fr1114,fr67,fr171,fr375,fr681,fr173,fr174,fr175,fr867,fr177,fr788,fr1076,fr1079,fr1080,fr1115,fr1101,fr1116,fr1083,fr1084,fr74],[624,816,312,345,891,312,312,312,156,1248,1560,468,728,60,297,936,342,60,1248,876,104,624]⟩,⟨[fr679,fr67,fr375,fr681,fr173,fr174,fr175,fr159,fr176,fr177,fr161,fr441,fr542,fr788,fr1079,fr1080,fr1115,fr1086,fr1087,fr1117,fr1083,fr1084,fr74],[12,252,6,12,12,3,24,24,24,9,1044,267,1554,526,522,522,777,54,24,1584,18,28,510]⟩,⟨[fr289,fr1114,fr171,fr375,fr681,fr173,fr174,fr175,fr867,fr159,fr176,fr177,fr427,fr788,fr1076,fr1077,fr1078,fr1080,fr1115,fr1101,fr1118,fr1084,fr74],[2604,1062,960,1302,1062,1062,651,6348,6510,240,5208,1953,12906,4340,2670,1254,1140,354,2730,3906,2100,1736,5574]⟩,⟨[fr284,fr391,fr237,fr1125,fr20,fr238,fr208,fr383,fr1126,fr209,fr240,fr241,fr824,fr819,fr185,fr243,fr63,fr427,fr1127,fr74],[4,6,6,2,6,4,2,2,2,2,1,8,4,2,8,3,14,3,4,1]⟩,⟨[fr391,fr237,fr1125,fr20,fr238,fr208,fr383,fr1126,fr209,fr240,fr241,fr824,fr185,fr242,fr243,fr63,fr427,fr1129,fr330,fr1130,fr74],[6,6,2,6,4,2,2,2,2,1,8,4,8,2,3,2,3,4,2,4,1]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr0,fr400,fr1,fr401,fr3,fr5,fr557,fr33,fr34,fr35,fr36,fr402,fr38,fr39,fr40,fr41,fr43,fr590,fr44,fr45,fr403,fr47],[8,10,6,4,24,6,8,8,8,4,24,1,8,6,2,14,4,4,12,1,4,4]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr429,fr0,fr417,fr85,fr123,fr2,fr4,fr430,fr128,fr129,fr10,fr11,fr12,fr14,fr132,fr431,fr16,fr44,fr432,fr135,fr47,fr26,fr126],[6,24,32,6,17,222,5,14,24,80,222,165,123,123,40,28,16,160,28,24,56,103,6]⟩,⟨[fr417,fr400,fr346,fr54,fr55,fr56,fr20,fr557,fr34,fr80,fr36,fr512,fr38,fr59,fr42,fr83,fr44,fr45,fr427,fr111,fr152,fr84,fr74],[80,8,2,224,24,10,60,8,8,44,60,7,4,74,14,2,88,13,40,28,222,28,22]⟩,⟨[fr0,fr417,fr435,fr20,fr123,fr79,fr2,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr436,fr26,fr126],[8,12,12,12,16,12,64,8,14,32,20,15,32,10,14,28,5,8,12,56,32]⟩,⟨[fr440,fr668,fr375,fr358,fr89,fr90,fr91,fr670,fr1133,fr173,fr536,fr641,fr1134,fr907,fr538,fr100,fr69,fr441,fr328,fr1135,fr1136,fr1137,fr207],[20184,6908,972,2442,41768,3750,872,3158,1558,3158,7252,15000,1875,17268,4398,1494,14504,5046,18726,8634,2368,5875,11550]⟩,⟨[fr440,fr668,fr375,fr89,fr91,fr17,fr1139,fr670,fr173,fr536,fr641,fr907,fr98,fr538,fr69,fr441,fr328,fr1135,fr1136,fr1140,fr163,fr207],[1280,205,240,2772,78,1028,140,205,205,488,1028,560,810,160,976,320,1200,280,208,140,1367,486]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr25,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,2,11,4,15,4,8,2,2]⟩,⟨[fr0,fr454,fr400,fr367,fr1,fr3,fr5,fr20,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr42,fr43,fr44,fr301,fr1144,fr1145,fr343,fr47],[280,175,91,56,273,602,427,84,266,280,266,224,784,336,329,168,295,448,280,127,434,658,56]⟩,⟨[fr0,fr1147,fr555,fr1,fr2,fr3,fr20,fr556,fr7,fr8,fr9,fr277,fr1148,fr11,fr14,fr15,fr17,fr25,fr301,fr18,fr697,fr503,fr19],[1116,422,902,68,112,708,218,1038,1116,1038,300,3050,143,450,2300,844,600,429,1008,14,1172,790,572]⟩,⟨[fr0,fr454,fr400,fr367,fr1,fr3,fr5,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr43,fr149,fr44,fr45,fr301,fr888,fr47],[120,52,30,24,37,98,46,82,120,82,32,208,16,36,237,72,8,38,64,13,30,44,24]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr659,fr113,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr665,fr90,fr69,fr63,fr244,fr301,fr432,fr666,fr667,fr26],[1,3,8,1,8,1,3,8,6,1,8,6,4,4,4,4,1,1,2,4,4,3]⟩,⟨[fr659,fr113,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr665,fr69,fr63,fr244,fr301,fr432,fr1168,fr508,fr667,fr26],[1,3,8,1,8,1,3,8,6,1,8,6,4,4,4,1,1,2,4,4,4,3]⟩,⟨[fr659,fr113,fr0,fr660,fr67,fr3,fr662,fr663,fr285,fr209,fr1176,fr665,fr90,fr69,fr63,fr244,fr301,fr1177,fr1168,fr1178,fr667,fr26],[2,6,8,12,2,4,6,5,8,6,2,5,4,20,4,1,4,10,4,16,4,4]⟩,⟨[fr659,fr113,fr0,fr660,fr67,fr662,fr663,fr285,fr209,fr1176,fr665,fr90,fr69,fr63,fr244,fr432,fr187,fr1179,fr1168,fr667,fr126],[2,6,8,12,2,6,5,8,6,2,5,4,20,4,1,10,12,16,4,4,6]⟩,⟨[fr289,fr113,fr0,fr985,fr67,fr171,fr669,fr3,fr671,fr173,fr674,fr90,fr69,fr441,fr432,fr840,fr1187,fr1188,fr839,fr1189,fr676,fr26],[4,4,32,4,4,76,10,24,20,21,10,16,16,4,12,12,45,24,16,8,16,8]⟩,⟨[fr289,fr668,fr67,fr375,fr669,fr670,fr671,fr173,fr673,fr674,fr69,fr301,fr1190,fr693,fr840,fr1182,fr1191,fr1192,fr1193,fr839,fr702,fr26],[16,66,16,80,8,66,32,72,96,85,64,32,48,16,64,77,16,6,112,64,32,96]⟩,⟨[fr113,fr668,fr680,fr726,fr671,fr173,fr674,fr44,fr1194,fr704,fr187,fr1190,fr693,fr1195,fr1191,fr1196,fr1192,fr1197,fr186,fr702,fr697],[56,56,2,14,36,5,16,56,42,4,8,12,4,20,4,4,5,2,2,4,4]⟩,⟨[fr0,fr668,fr171,fr680,fr3,fr670,fr726,fr671,fr173,fr674,fr90,fr44,fr69,fr432,fr840,fr333,fr1198,fr1185,fr676,fr26],[4,5,1,3,8,5,1,4,5,4,4,4,4,2,2,2,2,4,4,4]⟩,⟨[fr113,fr668,fr726,fr671,fr173,fr838,fr674,fr44,fr1194,fr704,fr1190,fr693,fr1195,fr1191,fr1196,fr1192,fr1199,fr702,fr697,fr1186],[56,56,16,36,5,2,16,64,42,8,8,4,20,4,4,5,2,4,4,4]⟩,⟨[fr659,fr113,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr209,fr665,fr90,fr69,fr63,fr244,fr432,fr1190,fr1200,fr1168,fr667,fr26],[1,3,8,1,8,1,3,7,6,1,6,4,4,4,4,1,3,1,8,4,4,2]⟩,⟨[fr659,fr113,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr665,fr90,fr69,fr63,fr244,fr432,fr1190,fr1201,fr1168,fr26],[1,3,8,1,8,1,3,7,6,1,8,6,4,4,4,4,1,3,1,4,4,2]⟩,⟨[fr659,fr113,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr665,fr90,fr69,fr63,fr244,fr432,fr1190,fr730,fr1168,fr667,fr26],[1,3,1,8,1,3,7,6,1,8,6,4,4,4,4,1,3,1,8,4,4,2]⟩,⟨[fr659,fr113,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr665,fr90,fr69,fr244,fr301,fr432,fr1168,fr888,fr667,fr26],[1,3,8,1,8,1,3,8,6,1,8,6,4,4,4,1,1,2,4,4,4,3]⟩]
private theorem frk28:FQ.allOk 22 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr440,fr392,fr567,fr20,fr79,fr89,fr44,fr568,fr173,fr174,fr175,fr159,fr52,fr177,fr69,fr441,fr427,fr376,fr163,fr443,fr74],[16,4,1,4,4,32,8,1,1,6,8,8,8,2,12,4,6,4,31,4,2]⟩,⟨[fr65,fr417,fr428,fr581,fr27,fr367,fr346,fr54,fr17,fr582,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr42,fr44,fr45,fr427,fr111,fr74,fr121],[76,124,76,34,76,16,47,248,152,34,34,54,152,62,30,43,94,38,108,31,24,16,162,94]⟩,⟨[fr0,fr445,fr1,fr2,fr3,fr5,fr27,fr572,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr14,fr15,fr17,fr25,fr18,fr931,fr1141,fr19],[180,244,179,176,470,414,370,188,180,188,212,594,28,268,458,1611,146,424,17,22,78,134,112]⟩,⟨[fr0,fr445,fr2,fr3,fr4,fr5,fr27,fr572,fr7,fr8,fr9,fr28,fr447,fr11,fr12,fr15,fr30,fr17,fr25,fr301,fr18,fr1142,fr1143,fr19],[5208,10150,7000,6300,868,3150,10416,7000,5208,7000,3374,23016,1575,8806,6846,5754,2728,6748,4725,9996,224,2728,19992,6300]⟩,⟨[fr0,fr1052,fr445,fr138,fr2,fr3,fr27,fr572,fr7,fr8,fr9,fr28,fr29,fr11,fr12,fr15,fr30,fr17,fr25,fr18,fr697,fr1142,fr1146,fr19],[5614,1274,2520,1274,3024,1274,4844,3794,5614,3794,1904,9940,504,3430,385,3444,1528,3808,1785,378,8148,1276,5348,1274]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr677,fr0,fr1180,fr679,fr85,fr171,fr1181,fr681,fr90,fr69,fr441,fr125,fr840,fr1182,fr1183,fr1184,fr1185,fr684,fr615,fr151,fr1186,fr676],[1,8,1,5,1,5,8,6,4,4,1,8,24,8,16,6,4,4,32,2,4,4]⟩,⟨[fr677,fr678,fr0,fr1180,fr679,fr85,fr680,fr3,fr681,fr682,fr671,fr173,fr641,fr674,fr90,fr44,fr69,fr441,fr301,fr125,fr735,fr676,fr26],[1,3,8,1,8,1,3,8,6,1,8,6,16,4,4,4,4,1,1,2,4,4,3]⟩,⟨[fr75,fr113,fr1207,fr0,fr486,fr79,fr401,fr3,fr582,fr33,fr34,fr35,fr36,fr488,fr41,fr90,fr42,fr43,fr44,fr45,fr301,fr584,fr1208,fr47],[14,136,12,24,112,14,16,44,46,24,46,62,160,3,120,64,18,56,124,3,80,112,60,12]⟩,⟨[fr75,fr113,fr1207,fr0,fr79,fr123,fr401,fr3,fr582,fr33,fr34,fr35,fr36,fr488,fr41,fr90,fr42,fr43,fr44,fr45,fr584,fr1213,fr1214,fr47],[58,1016,292,136,58,184,152,4,138,136,138,106,416,17,312,752,102,72,212,17,144,172,144,68]⟩,⟨[fr144,fr0,fr145,fr27,fr67,fr123,fr137,fr2,fr4,fr128,fr129,fr10,fr11,fr12,fr90,fr132,fr16,fr44,fr134,fr135,fr146,fr26,fr126],[28,72,112,112,28,154,112,582,1,72,128,302,211,54,280,92,132,256,18,72,112,529,308]⟩,⟨[fr122,fr0,fr79,fr123,fr2,fr4,fr17,fr127,fr128,fr129,fr130,fr11,fr12,fr131,fr90,fr20,fr132,fr133,fr44,fr134,fr125,fr135,fr26,fr126],[224,196,224,930,4636,86,2172,224,196,926,2172,708,147,638,2084,712,98,92,1852,49,448,196,2074,2308]⟩,⟨[fr0,fr454,fr400,fr367,fr123,fr580,fr557,fr1251,fr33,fr34,fr35,fr36,fr38,fr39,fr90,fr42,fr44,fr45,fr313,fr1252,fr307,fr26,fr126],[12,4,3,4,10,6,7,20,20,7,2,16,24,4,12,6,4,8,12,8,39,16,8]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr1255,fr967,fr968,fr969,fr41,fr526,fr69,fr397,fr1256,fr973,fr974,fr508,fr676,fr26],[2,12,8,12,4,12,1,12,2,16,32,6,4,48,24,11,16,4,4,4]⟩,⟨[fr75,fr0,fr581,fr3,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr41,fr42,fr44,fr151,fr657,fr1257,fr187,fr508,fr1258,fr47],[2,8,8,4,8,1,16,8,2,16,4,16,6,4,4,4,5,4,4,8,4]⟩,⟨[fr677,fr678,fr0,fr679,fr375,fr680,fr3,fr1181,fr681,fr1270,fr671,fr173,fr641,fr674,fr90,fr69,fr301,fr313,fr615,fr675,fr1271,fr26],[4,13,24,24,8,14,36,4,11,2,12,11,32,10,8,8,14,8,16,8,12,22]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr1255,fr967,fr968,fr969,fr41,fr90,fr526,fr397,fr1256,fr973,fr974,fr395,fr676,fr26],[2,12,8,12,4,12,1,12,2,16,32,4,6,48,24,11,16,4,4,4]⟩,⟨[fr75,fr0,fr581,fr3,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr151,fr1258,fr657,fr1257,fr187,fr397,fr47],[2,8,8,4,8,1,16,8,2,16,4,16,4,6,4,8,4,5,4,4,4]⟩,⟨[fr118,fr1218,fr0,fr454,fr400,fr52,fr367,fr3,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr90,fr42,fr44,fr45,fr313,fr148,fr26],[0,2,12,4,3,9,4,2,1,7,12,7,2,16,4,2,15,2,6,4,3,2,12,12]⟩,⟨[fr118,fr1218,fr0,fr454,fr400,fr52,fr367,fr401,fr3,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr44,fr45,fr313,fr151,fr398],[0,2,12,2,5,5,4,2,6,1,7,12,7,2,16,4,17,4,6,4,3,2,4,12]⟩,⟨[fr0,fr1350,fr392,fr567,fr20,fr123,fr79,fr568,fr671,fr173,fr175,fr90,fr917,fr69,fr441,fr301,fr855,fr735,fr393,fr443,fr26,fr126],[4,2,2,1,2,1,2,3,4,3,8,4,2,2,1,1,1,2,5,2,5,2]⟩,⟨[fr0,fr454,fr52,fr123,fr344,fr20,fr557,fr345,fr33,fr34,fr35,fr58,fr39,fr41,fr42,fr43,fr44,fr45,fr125,fr47,fr26,fr126],[8,2,52,8,8,24,2,1,8,2,4,20,24,3,6,2,8,1,2,4,22,30]⟩,⟨[fr0,fr454,fr52,fr367,fr344,fr5,fr557,fr345,fr33,fr34,fr35,fr36,fr39,fr41,fr17,fr42,fr149,fr44,fr45,fr301,fr125,fr1351,fr126],[24,14,22,8,9,2,14,1,24,14,4,32,10,24,4,12,4,8,6,12,2,12,20]⟩,⟨[fr0,fr454,fr52,fr344,fr580,fr557,fr33,fr34,fr35,fr36,fr39,fr17,fr42,fr44,fr45,fr301,fr125,fr1352,fr1353,fr1354,fr47,fr26],[32,24,32,6,18,24,32,24,3,24,16,8,9,16,8,36,4,8,10,4,16,4]⟩,⟨[fr0,fr454,fr52,fr344,fr5,fr557,fr345,fr33,fr34,fr35,fr36,fr39,fr17,fr42,fr149,fr44,fr45,fr125,fr1352,fr1355,fr1356,fr47,fr26],[32,44,92,66,20,44,2,112,44,8,64,36,8,24,38,16,29,4,8,15,40,16,4]⟩,⟨[fr0,fr454,fr52,fr344,fr3,fr580,fr557,fr33,fr34,fr35,fr36,fr39,fr90,fr17,fr42,fr149,fr44,fr301,fr125,fr1352,fr1353,fr1143,fr47],[48,44,52,6,16,34,44,48,44,5,40,28,4,40,15,16,32,24,20,24,22,16,48]⟩,⟨[fr0,fr454,fr52,fr580,fr557,fr33,fr34,fr35,fr36,fr39,fr90,fr42,fr149,fr44,fr301,fr1353,fr1355,fr1357,fr846,fr47,fr26,fr126],[60,34,42,32,34,40,34,4,32,22,2,12,16,24,21,16,2,10,12,12,9,18]⟩,⟨[fr550,fr392,fr20,fr171,fr346,fr79,fr551,fr44,fr568,fr173,fr174,fr175,fr159,fr176,fr177,fr161,fr69,fr427,fr178,fr443,fr74,fr121],[4,4,4,20,1,4,3,12,4,4,2,16,6,12,2,4,4,2,4,4,8,8]⟩,⟨[fr0,fr454,fr52,fr367,fr123,fr344,fr20,fr580,fr557,fr33,fr34,fr35,fr58,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr313,fr26,fr126],[48,12,204,16,29,31,76,4,12,48,12,8,64,16,74,24,8,16,12,20,8,86,112]⟩,⟨[fr0,fr1052,fr40,fr123,fr1053,fr2,fr20,fr27,fr572,fr7,fr8,fr9,fr21,fr447,fr22,fr11,fr13,fr15,fr16,fr17,fr25,fr301,fr26,fr126],[32,12,124,17,31,64,64,60,8,32,8,16,64,2,6,50,16,16,4,32,8,12,54,96]⟩]
private theorem frk29:FQ.allOk 23 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr1169,fr422,fr1170,fr55,fr1171,fr1172,fr1173,fr410],[1,1,1,1,1,2,1,4]⟩]
private theorem frk30:FQ.allOk 7 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr659,fr0,fr1167,fr660,fr67,fr661,fr3,fr662,fr663,fr285,fr209,fr326,fr705,fr665,fr90,fr63,fr244,fr432,fr1168,fr1178,fr395,fr667],[1,8,2,4,1,1,2,6,2,8,6,1,1,3,3,4,1,4,4,4,9,4]⟩,⟨[fr103,fr678,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr731,fr47],[2,5,20,2,16,2,4,6,16,13,20,13,4,32,38,8,12,8,4,16,20,4]⟩,⟨[fr113,fr789,fr0,fr1147,fr555,fr457,fr2,fr3,fr556,fr8,fr9,fr277,fr11,fr13,fr14,fr90,fr15,fr16,fr17,fr25,fr301,fr480,fr19,fr26],[16,0,24,11,7,5,16,18,18,18,8,48,23,4,49,13,16,4,16,4,11,24,8,13]⟩,⟨[fr0,fr454,fr123,fr557,fr33,fr34,fr35,fr36,fr402,fr39,fr90,fr42,fr43,fr44,fr45,fr301,fr584,fr1212,fr307,fr47,fr26,fr126],[8,4,20,2,8,2,6,24,1,10,42,6,4,12,1,4,8,24,66,4,48,36]⟩,⟨[fr1215,fr853,fr0,fr1216,fr668,fr680,fr3,fr670,fr726,fr671,fr173,fr641,fr674,fr90,fr44,fr69,fr441,fr432,fr151,fr675,fr1217,fr676],[0,2,8,2,4,1,2,6,2,8,6,16,3,4,8,4,1,4,4,4,4,4]⟩,⟨[fr1215,fr853,fr0,fr1216,fr668,fr680,fr3,fr670,fr726,fr671,fr173,fr641,fr674,fr90,fr44,fr151,fr675,fr163,fr703,fr1221,fr1177,fr676],[0,4,8,4,7,4,16,11,4,12,11,32,8,8,16,8,8,1,8,4,8,16]⟩,⟨[fr1215,fr853,fr0,fr668,fr680,fr3,fr670,fr726,fr671,fr173,fr641,fr674,fr90,fr44,fr432,fr151,fr675,fr1222,fr31,fr163,fr1221,fr676],[0,4,8,11,8,16,11,4,12,11,32,12,8,16,8,16,8,8,4,9,4,16]⟩,⟨[fr1215,fr853,fr0,fr1216,fr668,fr680,fr3,fr670,fr726,fr671,fr173,fr641,fr674,fr90,fr44,fr69,fr301,fr432,fr675,fr163,fr1242,fr676,fr26],[0,4,16,4,7,4,16,11,4,12,11,32,8,8,16,16,4,8,8,1,4,8,12]⟩,⟨[fr1215,fr853,fr0,fr1216,fr668,fr680,fr3,fr670,fr726,fr671,fr173,fr641,fr674,fr90,fr44,fr69,fr441,fr432,fr675,fr732,fr26],[0,2,12,2,4,2,6,6,1,8,6,16,3,4,4,4,1,2,4,4,4]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr41,fr90,fr42,fr44,fr45,fr956,fr47,fr26],[2,6,8,12,4,12,6,1,8,6,2,20,4,6,4,1,16,4,4]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr42,fr44,fr45,fr1254,fr47,fr26],[2,6,8,12,4,12,6,1,8,6,2,16,20,6,4,1,4,4,4]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr42,fr45,fr397,fr508,fr47,fr26],[2,6,8,12,4,12,6,1,8,6,2,16,20,6,1,4,4,4,4]⟩,⟨[fr103,fr678,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr41,fr42,fr44,fr301,fr508,fr1268,fr47,fr26],[2,7,20,2,16,2,4,10,24,11,12,11,4,32,42,12,8,10,8,8,4,14]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr1272,fr26],[2,6,8,12,4,12,6,1,8,6,2,16,20,4,6,4,1,4,4]⟩,⟨[fr103,fr678,fr0,fr400,fr367,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr1273,fr26],[2,6,8,12,4,4,8,6,1,8,6,2,16,20,4,6,4,1,4,4]⟩,⟨[fr103,fr0,fr85,fr52,fr3,fr1281,fr1282,fr968,fr72,fr39,fr69,fr225,fr301,fr1283,fr1284,fr1285,fr1195,fr1286,fr1287,fr702,fr676,fr26],[1,8,1,131,4,19,2,2,76,41,4,1,15,32,6,18,4,3,2,37,4,19]⟩,⟨[fr103,fr0,fr85,fr52,fr3,fr1281,fr1282,fr968,fr72,fr69,fr225,fr301,fr1283,fr1298,fr1299,fr1300,fr1195,fr1286,fr1287,fr702,fr676,fr26],[1,8,1,131,4,19,43,2,76,4,1,56,73,35,59,41,4,3,43,78,4,60]⟩,⟨[fr103,fr678,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr301,fr1268,fr397,fr47,fr26],[2,7,20,2,16,2,4,10,24,11,12,11,4,32,42,8,12,10,8,8,4,14]⟩,⟨[fr103,fr678,fr0,fr400,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr45,fr1316,fr47,fr26],[2,6,8,12,4,12,6,1,8,6,2,16,20,4,6,1,4,4,4]⟩,⟨[fr103,fr0,fr400,fr52,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr90,fr42,fr44,fr45,fr1010,fr47,fr26],[2,8,6,34,4,12,6,1,8,6,2,16,4,6,4,1,20,4,4]⟩,⟨[fr103,fr678,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr730,fr47,fr26],[2,5,2,16,2,4,6,16,13,20,13,4,32,38,8,12,8,4,6,20,4,10]⟩,⟨[fr103,fr678,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr734,fr47,fr26],[2,5,20,2,16,2,4,6,16,13,13,4,32,38,8,12,8,4,6,20,4,10]⟩,⟨[fr289,fr1317,fr1318,fr668,fr67,fr383,fr481,fr89,fr90,fr1319,fr670,fr173,fr252,fr175,fr483,fr484,fr100,fr327,fr63,fr328,fr1135,fr254,fr163],[14,72,14,1,14,4,22,120,52,4,1,1,20,16,16,6,4,22,40,36,8,12,145]⟩,⟨[fr103,fr1215,fr1218,fr0,fr400,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr41,fr90,fr20,fr42,fr44,fr45,fr151,fr152,fr187,fr1321,fr47],[2,0,8,8,6,4,6,5,8,6,2,16,16,4,8,6,4,1,20,6,12,16,4]⟩,⟨[fr103,fr0,fr400,fr52,fr724,fr3,fr557,fr955,fr33,fr34,fr35,fr110,fr90,fr42,fr44,fr45,fr1010,fr47,fr26],[2,8,6,34,4,12,6,1,8,6,2,16,4,6,4,1,20,4,4]⟩,⟨[fr0,fr1216,fr375,fr1382,fr5,fr1383,fr670,fr671,fr173,fr641,fr907,fr673,fr917,fr69,fr441,fr301,fr369,fr1384,fr1182,fr735,fr26,fr126],[48,28,16,12,4,4,35,48,28,64,16,20,8,16,12,36,8,7,16,16,12,16]⟩,⟨[fr391,fr1114,fr392,fr20,fr171,fr375,fr346,fr551,fr681,fr173,fr174,fr175,fr1390,fr159,fr176,fr177,fr161,fr69,fr427,fr74,fr121],[6,4,6,6,16,2,1,4,2,2,1,8,1,4,3,3,6,2,1,5,10]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr504,fr505,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,4,7,4,15,4,8,4,0,2]⟩,⟨[fr0,fr555,fr138,fr123,fr2,fr556,fr952,fr7,fr8,fr9,fr277,fr517,fr11,fr573,fr13,fr90,fr15,fr17,fr504,fr505,fr18,fr126],[82,58,14,102,248,58,300,82,58,55,164,82,212,88,34,54,41,110,232,0,14,204]⟩,⟨[fr659,fr0,fr660,fr67,fr662,fr663,fr285,fr209,fr664,fr705,fr665,fr69,fr1366,fr63,fr432,fr1168,fr1397,fr667],[1,4,3,1,3,1,1,3,4,2,1,4,1,2,2,2,3,2]⟩,⟨[fr103,fr0,fr400,fr724,fr3,fr5,fr557,fr955,fr34,fr35,fr357,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr213,fr956,fr47],[6,12,6,1,8,2,6,3,6,3,10,8,25,9,2,6,0,4,12,24,6]⟩,⟨[fr0,fr724,fr3,fr5,fr1281,fr1255,fr969,fr1427,fr69,fr1428,fr1429,fr1430,fr1431,fr1432,fr213,fr1433,fr1434,fr1435,fr676],[4,1,4,4,4,1,8,2,2,14,0,4,12,6,12,3,12,2,2]⟩]
private theorem frk31:FQ.allOk 22 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr1227,fr1228,fr1229,fr1230,fr1231,fr1232,fr1233,fr741],[1,1,1,4,4,4,4,11]⟩]
private theorem frk32:FQ.allOk 8 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr790,fr818,fr0,fr1244,fr742,fr55,fr622,fr285,fr209,fr241,fr819,fr242,fr63,fr244,fr427,fr816,fr822,fr333,fr823,fr74],[0,2,8,5,1,4,6,8,6,16,3,1,4,1,5,4,4,6,4,3]⟩,⟨[fr208,fr3,fr1329,fr738,fr1176,fr90,fr93,fr301,fr1330,fr1331,fr774,fr1332,fr46,fr1333,fr693,fr694,fr1334,fr1335,fr26],[88,60,16,64,20,4,4,43,32,4,24,22,64,16,16,16,116,28,7]⟩,⟨[fr798,fr791,fr0,fr1336,fr1337,fr55,fr1338,fr1339,fr285,fr209,fr1340,fr665,fr293,fr1341,fr186,fr1342,fr1343,fr1344,fr1345,fr965],[0,8,16,2,2,2,1,4,16,4,4,14,8,2,36,8,15,8,4,12]⟩,⟨[fr790,fr791,fr0,fr1346,fr792,fr3,fr622,fr285,fr209,fr665,fr90,fr63,fr301,fr794,fr624,fr1347,fr694,fr822,fr667,fr26],[0,8,24,22,9,42,22,24,22,15,16,16,22,16,8,7,13,32,24,10]⟩,⟨[fr1358,fr892,fr1359,fr185,fr894,fr1360],[4,1,8,12,3,2]⟩,⟨[fr251,fr0,fr1302,fr3,fr1498,fr385,fr1499,fr673,fr674,fr63,fr1422,fr1423,fr213,fr996,fr1500,fr163,fr667],[2,4,1,4,1,8,2,2,1,2,0,10,12,8,2,4,2]⟩,⟨[fr284,fr892,fr185,fr1531,fr1532,fr1533,fr1534,fr1535,fr74],[24,33,264,48,22,99,44,24,4]⟩,⟨[fr284,fr892,fr1536,fr1531,fr1532,fr1466,fr1534,fr1535,fr74],[24,231,264,48,154,99,44,24,4]⟩,⟨[fr1578,fr1579,fr1580,fr55,fr56,fr1581,fr802,fr1582,fr804,fr960,fr806,fr1583,fr1584,fr1585,fr1341,fr992,fr1586,fr1587,fr746],[7,1,7,2,8,1,1,4,1,4,8,14,4,0,2,4,1,4,30]⟩,⟨[fr1579,fr55,fr802,fr1593,fr804,fr960,fr806,fr1484,fr242,fr1584,fr1585,fr1341,fr992,fr1594,fr1595,fr1596,fr1587,fr741],[1,2,1,6,1,4,1,6,6,4,0,2,4,7,7,10,4,2]⟩,⟨[fr0,fr742,fr208,fr383,fr1,fr3,fr5,fr622,fr209,fr1627,fr705,fr665,fr1366,fr63,fr1494,fr1495,fr794,fr1628],[12,11,1,4,4,8,22,7,7,2,18,4,6,4,6,0,4,12]⟩,⟨[fr0,fr383,fr1,fr3,fr622,fr209,fr1627,fr665,fr623,fr63,fr1688,fr1689,fr1690,fr1691,fr1692,fr794,fr1693],[120,40,40,80,152,70,20,40,728,40,80,150,80,20,205,215,108]⟩,⟨[fr0,fr742,fr383,fr1,fr3,fr5,fr285,fr209,fr1627,fr665,fr1366,fr623,fr63,fr1494,fr1495,fr1699,fr794,fr1657],[12,4,4,4,8,4,18,7,2,4,6,6,4,0,22,7,11,6]⟩]
private theorem frk33:FQ.allOk 19 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr75,fr0,fr581,fr52,fr367,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr44,fr45,fr301,fr448,fr731],[2,12,7,3,4,4,12,2,7,1,12,7,2,16,8,18,4,6,4,3,12,4,16]⟩,⟨[fr75,fr118,fr1218,fr0,fr581,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr90,fr27,fr42,fr44,fr45,fr448,fr151,fr152,fr584,fr47,fr26],[2,0,40,8,6,4,52,20,6,21,8,6,2,16,4,40,6,4,1,40,80,6,80,4,4]⟩,⟨[fr118,fr1218,fr0,fr486,fr581,fr52,fr401,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr90,fr27,fr42,fr44,fr45,fr301,fr448,fr731,fr47],[0,40,8,2,4,72,2,44,18,6,19,8,6,2,16,72,4,38,6,4,1,4,36,84,4]⟩,⟨[fr118,fr1218,fr0,fr486,fr581,fr367,fr3,fr953,fr582,fr954,fr33,fr34,fr35,fr36,fr38,fr39,fr90,fr27,fr42,fr44,fr45,fr448,fr151,fr307,fr26],[0,32,12,4,3,4,32,16,7,15,12,7,2,16,64,2,2,30,6,4,3,32,48,69,12]⟩,⟨[fr0,fr905,fr170,fr637,fr27,fr137,fr640,fr671,fr173,fr641,fr907,fr673,fr90,fr908,fr69,fr441,fr301,fr855,fr1248,fr675,fr393,fr182,fr26],[4,3,2,1,2,2,4,4,4,12,4,3,3,2,6,1,2,14,6,6,8,2,4]⟩,⟨[fr0,fr1051,fr428,fr27,fr52,fr123,fr137,fr356,fr17,fr562,fr33,fr34,fr35,fr58,fr39,fr42,fr149,fr44,fr45,fr146,fr26,fr126],[16,4,8,8,100,15,8,17,52,4,16,4,4,32,38,12,8,8,4,8,46,64]⟩,⟨[fr0,fr1051,fr428,fr27,fr52,fr137,fr356,fr562,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr291,fr146,fr26,fr126],[8,4,2,2,4,2,2,4,8,4,1,8,2,6,5,2,2,2,3,2,2,1,4]⟩,⟨[fr75,fr0,fr486,fr79,fr367,fr344,fr5,fr953,fr582,fr33,fr34,fr35,fr36,fr38,fr39,fr147,fr41,fr42,fr44,fr45,fr448,fr148,fr26,fr126],[15,12,7,15,4,3,16,1,7,12,7,2,16,4,20,28,12,6,4,3,2,78,12,4]⟩,⟨[fr103,fr416,fr1055,fr105,fr418,fr107,fr85,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr59,fr61,fr242,fr42,fr44,fr427,fr1098,fr74],[2,8,3,8,1,8,2,1,16,2,4,4,4,16,1,33,3,12,8,3,4,5]⟩,⟨[fr103,fr416,fr1055,fr105,fr418,fr107,fr85,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr59,fr82,fr61,fr242,fr44,fr427,fr599,fr74],[6,24,9,24,3,24,6,3,48,6,12,12,8,48,3,12,7,9,24,9,8,15]⟩,⟨[fr75,fr0,fr581,fr79,fr52,fr582,fr487,fr33,fr34,fr35,fr36,fr37,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr141,fr657,fr47],[1,4,3,1,3,3,1,4,3,1,8,4,2,9,3,1,2,3,0,2,4,2]⟩,⟨[fr75,fr0,fr581,fr79,fr52,fr582,fr487,fr34,fr35,fr36,fr37,fr39,fr41,fr17,fr42,fr149,fr44,fr513,fr514,fr141,fr1173,fr47],[1,4,2,1,2,2,1,2,1,8,4,2,9,4,3,1,2,0,1,2,4,2]⟩,⟨[fr122,fr0,fr108,fr457,fr2,fr3,fr1507,fr129,fr1508,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr1522,fr1537,fr213,fr1509,fr584,fr1520,fr1525,fr1521,fr1538,fr26],[696,990,462,66,132,132,231,660,1254,33,715,33,638,1320,0,2640,6,462,3531,2541,792,220,234,231,462,710]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr532,fr82,fr61,fr42,fr44,fr513,fr514,fr427,fr163,fr1559,fr74],[9,8,16,4,8,5,1,16,2,4,4,4,16,6,4,13,4,8,3,0,3,3,4,5]⟩,⟨[fr416,fr105,fr418,fr107,fr85,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr82,fr61,fr242,fr44,fr1096,fr501,fr152,fr74],[12,6,6,12,3,6,24,12,6,6,4,24,6,8,9,12,3,4,9,12]⟩,⟨[fr416,fr105,fr418,fr107,fr85,fr109,fr54,fr55,fr562,fr34,fr80,fr110,fr532,fr59,fr82,fr242,fr42,fr86,fr44,fr513,fr514,fr1096,fr1561,fr74],[20,10,10,20,5,5,40,10,10,10,10,40,10,5,17,10,10,5,20,5,0,5,7,20]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr52,fr120,fr54,fr56,fr562,fr34,fr80,fr110,fr532,fr59,fr82,fr42,fr86,fr44,fr513,fr514,fr74,fr121],[1,4,4,2,4,1,21,6,8,5,2,2,2,8,16,7,2,2,8,4,8,0,4,12]⟩,⟨[fr416,fr417,fr105,fr418,fr107,fr53,fr54,fr55,fr56,fr20,fr562,fr34,fr80,fr36,fr419,fr512,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr513,fr514],[20,20,20,16,20,12,40,24,24,32,12,12,14,48,2,3,8,18,7,10,46,10,4,28,10,0]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr401,fr582,fr487,fr34,fr35,fr36,fr39,fr41,fr90,fr17,fr42,fr149,fr44,fr513,fr514,fr141,fr213,fr846,fr126],[1,30,8,2,1,2,10,5,10,5,40,4,47,6,20,15,3,10,0,15,10,30,10,6]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr367,fr582,fr487,fr33,fr34,fr35,fr36,fr39,fr41,fr90,fr42,fr44,fr513,fr514,fr141,fr1572,fr657,fr126],[1,12,2,5,1,4,7,4,12,7,2,16,1,20,3,6,4,6,0,8,8,16,8]⟩,⟨[fr75,fr0,fr486,fr581,fr79,fr367,fr401,fr582,fr487,fr34,fr35,fr36,fr39,fr41,fr90,fr17,fr42,fr149,fr44,fr513,fr514,fr141,fr1173,fr126],[1,30,8,2,1,10,2,10,5,10,5,40,4,47,6,20,15,3,10,0,15,10,30,6]⟩,⟨[fr75,fr0,fr486,fr79,fr367,fr401,fr3,fr953,fr582,fr34,fr35,fr36,fr38,fr41,fr90,fr42,fr44,fr513,fr514,fr448,fr1620,fr213,fr1621,fr151],[1,12,1,1,4,7,18,2,1,1,2,16,8,21,4,6,4,0,18,4,16,24,12,2]⟩,⟨[fr416,fr583,fr105,fr418,fr107,fr53,fr116,fr54,fr55,fr56,fr562,fr34,fr80,fr36,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr74],[8,4,8,2,8,5,2,16,14,2,6,6,8,24,8,4,3,4,23,4,4,16,2]⟩,⟨[fr103,fr416,fr105,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr1748,fr74],[11,44,44,44,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,25,38]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr956,fr74],[11,44,44,25,44,11,6,10,52,20,12,19,19,16,3,4,13,73,15,22,9,32,76,38]⟩,⟨[fr103,fr416,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr1763,fr74],[11,44,25,44,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,44,38]⟩,⟨[fr103,fr105,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr1764,fr74],[11,44,25,44,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,44,38]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr394],[11,44,44,25,44,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,38]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr397,fr74],[11,44,44,25,44,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,38]⟩,⟨[fr103,fr416,fr105,fr418,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr654,fr74],[11,44,44,25,11,6,10,52,20,12,19,19,16,76,3,4,13,73,15,22,9,32,44,38]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr367,fr109,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr42,fr86,fr44,fr206,fr74],[11,44,44,25,44,11,6,10,20,12,19,19,16,76,3,4,13,73,15,22,9,32,52,38]⟩,⟨[fr103,fr416,fr105,fr418,fr107,fr85,fr367,fr109,fr54,fr55,fr17,fr562,fr34,fr80,fr110,fr1747,fr59,fr82,fr61,fr242,fr86,fr44,fr599,fr74],[33,132,132,75,132,33,18,30,156,60,36,57,57,26,228,9,12,39,43,45,27,96,44,114]⟩]
private theorem frk34:FQ.allOk 24 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr1215,fr1218,fr0,fr578,fr52,fr724,fr3,fr579,fr33,fr34,fr35,fr41,fr90,fr44,fr1322,fr1198,fr1006,fr1323,fr47,fr26],[0,6,12,15,3,12,36,15,12,15,2,28,12,12,12,6,12,4,12,24]⟩,⟨[fr852,fr791,fr0,fr1348,fr569,fr208,fr661,fr3,fr691,fr570,fr285,fr209,fr326,fr665,fr90,fr63,fr244,fr301,fr310,fr1168,fr788,fr26],[0,2,12,2,5,5,2,6,1,7,12,7,4,1,4,4,3,4,2,4,4,8]⟩,⟨[fr1215,fr1218,fr544,fr578,fr52,fr367,fr724,fr3,fr579,fr33,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr730,fr47,fr26],[0,4,4,9,1,4,4,12,13,20,13,4,32,36,8,12,8,4,4,20,4,12]⟩,⟨[fr1215,fr1218,fr0,fr544,fr578,fr52,fr367,fr724,fr3,fr579,fr34,fr35,fr110,fr41,fr90,fr42,fr44,fr45,fr301,fr734,fr47,fr26],[0,4,20,4,9,1,4,4,12,13,13,4,32,36,8,12,8,4,4,20,4,12]⟩,⟨[fr251,fr495,fr238,fr171,fr496,fr358,fr370,fr89,fr91,fr93,fr69,fr497,fr94,fr95,fr498,fr98,fr52,fr101,fr102,fr366,fr207,fr222],[8,18,8,184,16,24,55,36,6,120,76,17,42,120,9,126,27,34,84,34,28,192]⟩,⟨[fr0,fr1348,fr383,fr1365,fr5,fr691,fr570,fr285,fr209,fr326,fr705,fr1366,fr63,fr244,fr301,fr310,fr1367,fr666,fr694,fr26,fr126],[48,28,16,12,4,4,35,48,28,16,20,8,16,12,36,8,7,16,16,12,16]⟩,⟨[fr284,fr0,fr1370,fr238,fr383,fr55,fr570,fr285,fr209,fr241,fr819,fr632,fr63,fr244,fr427,fr1371,fr1367,fr816,fr1372,fr1206,fr74],[1,36,17,1,12,16,22,20,17,48,12,4,12,1,35,16,5,12,16,20,21]⟩,⟨[fr0,fr553,fr138,fr1,fr2,fr3,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18],[74,17,6,40,184,80,117,17,74,17,43,148,83,111,34,142,37,9,86,37,0,6]⟩,⟨[fr0,fr553,fr138,fr123,fr2,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18,fr26,fr126],[44,8,12,11,160,8,44,8,34,88,62,27,16,37,22,18,68,22,0,12,78,22]⟩,⟨[fr289,fr0,fr669,fr3,fr5,fr1275,fr1276,fr940,fr1421,fr63,fr1422,fr1423,fr1424,fr1425,fr213,fr855,fr1426,fr667],[12,4,1,4,4,4,1,8,2,2,0,22,4,6,12,3,2,2]⟩,⟨[fr0,fr3,fr1275,fr1276,fr940,fr1421,fr483,fr673,fr90,fr17,fr917,fr63,fr1422,fr1423,fr310,fr1492,fr213,fr855,fr996,fr1426,fr667],[12,8,1,4,24,12,4,3,3,1,3,6,0,27,2,7,36,1,24,6,6]⟩,⟨[fr289,fr668,fr375,fr1387,fr55,fr56,fr670,fr1505,fr173,fr174,fr175,fr867,fr159,fr176,fr177,fr161,fr69,fr539,fr540,fr745],[6,6,6,1,2,2,6,3,6,3,24,10,8,25,9,2,6,0,4,18]⟩,⟨[fr0,fr1539,fr17,fr801,fr85,fr102,fr1486,fr1487,fr1540,fr1541,fr1542,fr1543,fr213,fr1544,fr1545,fr624,fr1546,fr1547,fr1548,fr1549,fr1550],[4,24,2,1,2,6,0,11,1,14,11,15,15,11,6,4,6,4,1,1,2]⟩,⟨[fr0,fr553,fr138,fr1,fr2,fr3,fr5,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18],[74,17,6,40,184,80,117,17,74,17,43,148,83,111,34,142,37,9,86,37,0,6]⟩,⟨[fr0,fr553,fr138,fr123,fr2,fr554,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr504,fr505,fr18,fr26,fr126],[44,8,12,11,160,8,44,8,34,88,62,27,16,37,22,18,68,22,0,12,78,22]⟩,⟨[fr289,fr0,fr985,fr375,fr670,fr1001,fr173,fr906,fr673,fr674,fr17,fr177,fr917,fr69,fr539,fr540,fr213,fr1576],[1,6,2,2,2,1,2,1,2,8,1,3,1,2,0,3,6,8]⟩,⟨[fr289,fr0,fr668,fr375,fr5,fr670,fr1001,fr671,fr173,fr906,fr175,fr673,fr838,fr674,fr177,fr262,fr69,fr213,fr1577,fr148],[24,24,11,8,12,11,12,12,11,4,32,20,20,32,12,33,8,12,32,32]⟩,⟨[fr289,fr0,fr668,fr375,fr670,fr1001,fr671,fr173,fr906,fr175,fr673,fr674,fr17,fr177,fr917,fr262,fr69,fr213,fr1577,fr151],[12,24,11,8,11,12,12,11,4,32,8,32,12,12,4,21,8,12,32,16]⟩,⟨[fr289,fr0,fr383,fr1275,fr1276,fr938,fr939,fr940,fr673,fr387,fr917,fr63,fr1422,fr1423,fr1592,fr920,fr1424,fr213,fr855,fr151],[3,6,2,11,3,14,1,8,2,3,23,2,0,11,8,14,11,14,3,48]⟩,⟨[fr289,fr0,fr383,fr1276,fr1597,fr939,fr940,fr674,fr387,fr63,fr1422,fr1423,fr1592,fr920,fr1598,fr1599,fr163,fr213,fr996,fr151],[2,12,4,6,5,2,16,21,6,4,0,22,16,1,5,4,27,28,26,4]⟩,⟨[fr289,fr0,fr985,fr375,fr670,fr1001,fr173,fr906,fr175,fr673,fr17,fr177,fr917,fr69,fr539,fr540,fr213,fr1622],[1,6,2,2,2,1,2,1,8,2,1,3,1,2,0,3,6,8]⟩,⟨[fr289,fr0,fr985,fr375,fr670,fr1001,fr173,fr906,fr175,fr673,fr674,fr17,fr177,fr917,fr69,fr539,fr540,fr1173],[1,6,2,2,2,1,2,1,8,2,8,1,3,1,2,0,3,6]⟩,⟨[fr0,fr1,fr3,fr5,fr579,fr33,fr34,fr35,fr545,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr1322,fr1623,fr47],[32,16,48,40,24,72,24,5,8,24,56,15,24,16,48,0,6,40,16]⟩,⟨[fr578,fr1,fr3,fr5,fr579,fr35,fr545,fr41,fr42,fr149,fr44,fr513,fr514,fr1322,fr1637,fr1638,fr1639,fr1640,fr1641,fr47],[96,16,144,16,24,5,8,56,15,24,16,0,48,6,56,24,32,64,24,16]⟩,⟨[fr0,fr1,fr3,fr5,fr579,fr34,fr35,fr545,fr41,fr44,fr513,fr514,fr1323,fr1648,fr1649,fr1650,fr1651,fr1652,fr1653,fr47],[896,448,1344,640,552,672,1456,224,12096,448,2016,0,1150,881,96,30,113,4368,312,448]⟩,⟨[fr0,fr578,fr1,fr3,fr5,fr579,fr33,fr34,fr35,fr110,fr545,fr41,fr42,fr149,fr44,fr513,fr514,fr1701,fr47],[4,5,2,6,2,3,7,3,1,8,1,10,3,6,2,1,0,3,2]⟩,⟨[fr0,fr985,fr171,fr375,fr1368,fr5,fr670,fr1001,fr671,fr173,fr175,fr673,fr17,fr917,fr69,fr539,fr540,fr1182,fr1718,fr675,fr126],[24,14,12,8,5,2,14,3,24,14,32,10,6,10,8,12,0,5,4,8,10]⟩,⟨[fr1720,fr52,fr375,fr1721,fr5,fr998,fr968,fr224,fr39,fr41,fr17,fr526,fr149,fr69,fr1428,fr1429,fr693,fr1722,fr997,fr510,fr126],[4,15,2,2,1,1,1,8,3,6,2,3,3,2,0,3,8,8,14,4,4]⟩]
private theorem frk35:FQ.allOk 21 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr188,fr594],[1,8,2,3]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr759,fr763,fr90,fr92,fr1412,fr1413,fr1414,fr1415,fr767,fr1416,fr1417,fr1418,fr1419,fr461,fr1420],[7,7,2,8,1,2,4,8,1,1,0,2,4,14,1]⟩,⟨[fr759,fr90,fr92,fr1412,fr1413,fr1414,fr1415,fr767,fr1418,fr1420,fr1501,fr1419,fr291],[1,4,2,2,4,8,1,2,4,2,1,8,14]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr185,fr373,fr374],[1,8,3,2]⟩,⟨[fr184,fr373,fr188,fr882],[1,3,2,8]⟩]
private theorem frk36:FQ.allOk 15 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr277,fr11,fr90,fr16,fr17,fr25,fr18,fr1245,fr1246,fr1247,fr142,fr306,fr26],[2,8,8,7,8,2,8,6,32,12,7,8,7,24,2,10,8,16,2,4,42,16,16,39,8,16]⟩,⟨[fr122,fr0,fr304,fr909,fr78,fr79,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr11,fr14,fr90,fr16,fr17,fr25,fr18,fr342,fr142,fr306,fr26],[6,24,24,21,24,6,24,18,96,36,21,24,21,16,72,6,2,30,24,48,6,12,16,117,24,48]⟩,⟨[fr122,fr0,fr1349,fr304,fr909,fr78,fr79,fr123,fr115,fr457,fr2,fr3,fr910,fr7,fr8,fr9,fr277,fr14,fr90,fr15,fr17,fr25,fr18,fr151,fr398,fr306],[67,236,43,126,136,126,67,55,126,79,64,48,179,236,179,71,488,496,244,181,142,59,8,134,362,126]⟩,⟨[fr0,fr1250,fr304,fr909,fr78,fr123,fr115,fr139,fr2,fr910,fr7,fr8,fr9,fr28,fr29,fr14,fr90,fr15,fr30,fr16,fr17,fr25,fr301,fr18,fr731,fr306],[656,246,396,270,396,123,396,123,544,516,656,516,280,1476,28,1326,738,526,14,450,560,164,1052,68,2008,396]⟩,⟨[fr489,fr0,fr490,fr108,fr40,fr123,fr491,fr2,fr4,fr20,fr107,fr923,fr492,fr7,fr8,fr9,fr21,fr493,fr11,fr12,fr15,fr24,fr17,fr494,fr19,fr26,fr126],[12,64,168,12,1380,139,357,48,8,624,148,16,96,64,16,224,624,76,718,180,64,192,448,192,64,190,1120]⟩,⟨[fr75,fr77,fr1556,fr78,fr79,fr115,fr116,fr54,fr55,fr656,fr1557,fr34,fr80,fr36,fr81,fr38,fr59,fr82,fr61,fr242,fr42,fr83,fr44,fr513,fr514,fr745,fr117,fr74],[55,44,66,44,11,44,30,60,60,66,22,66,51,264,72,28,61,15,265,26,81,14,102,0,23,118,44,44]⟩]
private theorem frk37:FQ.allOk 26 frc37=true:=by decide +kernel
@[reducible] private noncomputable def frc38:List FQ.C:=[⟨[fr0,fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr313,fr1361,fr26,fr126],[24,14,8,6,2,2,14,24,14,4,32,8,10,39,12,4,8,6,18,4,15,6,8]⟩,⟨[fr0,fr454,fr52,fr367,fr344,fr5,fr580,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr313,fr1362,fr26,fr126],[12,7,43,4,3,1,1,12,7,2,16,4,5,12,6,2,4,3,9,2,7,3,4]⟩,⟨[fr0,fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr149,fr44,fr45,fr301,fr313,fr1363,fr1364,fr26,fr126],[48,28,16,12,4,4,43,48,28,8,64,16,20,48,8,16,12,36,8,15,24,12,16]⟩,⟨[fr0,fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr313,fr1363,fr1010,fr26,fr126],[48,28,16,12,4,4,67,48,28,8,64,16,20,24,8,16,12,36,8,39,48,12,16]⟩,⟨[fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr313,fr1363,fr730,fr26,fr126],[28,16,12,4,4,43,48,28,8,64,16,20,48,24,8,16,12,36,8,15,48,12,16]⟩,⟨[fr0,fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr313,fr1363,fr704,fr398,fr126],[48,28,16,12,4,4,43,48,28,8,64,16,20,48,24,8,16,12,8,15,24,48,16]⟩,⟨[fr0,fr454,fr367,fr344,fr5,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr42,fr149,fr44,fr45,fr301,fr313,fr1385,fr307,fr26,fr126],[12,7,4,3,1,1,7,12,7,2,16,4,5,6,2,4,3,9,2,12,39,3,4]⟩,⟨[fr0,fr454,fr400,fr367,fr344,fr580,fr557,fr33,fr34,fr35,fr36,fr38,fr39,fr41,fr42,fr149,fr44,fr45,fr301,fr313,fr1363,fr731,fr126],[48,24,4,16,8,4,41,48,28,8,64,16,16,52,24,8,16,12,48,8,13,32,8]⟩,⟨[fr289,fr65,fr550,fr170,fr567,fr27,fr67,fr1387,fr54,fr55,fr568,fr173,fr175,fr159,fr176,fr242,fr69,fr427,fr1388,fr1389,fr74],[2,8,3,8,1,8,2,1,16,2,4,4,16,1,1,3,8,3,4,8,5]⟩,⟨[fr0,fr445,fr1,fr139,fr2,fr3,fr5,fr572,fr7,fr8,fr9,fr28,fr316,fr29,fr11,fr13,fr14,fr15,fr30,fr17,fr504,fr505],[4,4,3,1,8,8,4,4,4,4,4,12,4,4,4,2,12,2,2,8,4,0]⟩,⟨[fr677,fr0,fr679,fr85,fr171,fr681,fr682,fr173,fr641,fr683,fr673,fr674,fr44,fr917,fr69,fr539,fr540,fr125,fr213,fr735,fr676],[1,4,2,1,2,2,1,2,8,4,2,1,4,1,2,0,1,2,4,2,2]⟩,⟨[fr677,fr679,fr85,fr171,fr681,fr1404,fr173,fr174,fr641,fr1405,fr159,fr176,fr44,fr177,fr161,fr69,fr539,fr540,fr565,fr745,fr873],[1,2,1,2,2,1,2,1,8,4,2,9,4,3,1,2,0,1,2,4,2]⟩,⟨[fr65,fr170,fr567,fr27,fr67,fr89,fr568,fr173,fr174,fr175,fr867,fr159,fr379,fr176,fr242,fr161,fr69,fr539,fr540,fr1560,fr377,fr393,fr74],[12,6,6,12,3,24,6,6,4,24,12,6,6,2,3,6,12,6,0,3,4,9,12]⟩,⟨[fr65,fr567,fr27,fr67,fr171,fr89,fr568,fr173,fr174,fr175,fr159,fr379,fr176,fr177,fr69,fr539,fr540,fr427,fr1560,fr1117,fr74],[2,1,2,1,1,4,1,1,1,4,4,1,3,1,2,1,0,1,1,2,1]⟩,⟨[fr65,fr170,fr567,fr27,fr67,fr89,fr568,fr173,fr174,fr175,fr867,fr379,fr176,fr242,fr177,fr69,fr539,fr540,fr427,fr186,fr1492,fr74],[2,2,1,2,2,4,1,1,1,4,2,1,3,1,1,2,1,0,1,2,2,1]⟩,⟨[fr65,fr428,fr581,fr27,fr367,fr109,fr54,fr55,fr582,fr34,fr80,fr110,fr532,fr512,fr82,fr61,fr242,fr42,fr44,fr513,fr514,fr427,fr111,fr393,fr74],[78,78,33,78,16,4,156,8,33,33,39,140,62,4,23,105,47,39,78,31,0,47,8,86,31]⟩,⟨[fr0,fr445,fr138,fr1,fr139,fr2,fr3,fr5,fr572,fr7,fr8,fr9,fr28,fr447,fr29,fr11,fr13,fr14,fr15,fr30,fr17,fr504,fr505],[100,110,28,57,29,32,172,78,82,100,82,64,228,14,84,84,8,264,50,42,128,50,0]⟩,⟨[fr677,fr1573,fr679,fr85,fr375,fr1574,fr681,fr1404,fr173,fr174,fr641,fr159,fr176,fr242,fr44,fr177,fr161,fr69,fr539,fr540,fr565,fr745,fr121],[1,8,2,1,10,2,10,5,10,5,40,4,47,6,20,15,3,10,0,15,10,30,6]⟩,⟨[fr677,fr0,fr1180,fr679,fr85,fr375,fr680,fr681,fr682,fr671,fr173,fr641,fr673,fr674,fr90,fr44,fr69,fr539,fr540,fr125,fr735],[1,12,2,5,1,4,2,7,2,12,7,16,1,4,3,8,4,6,0,4,4]⟩,⟨[fr0,fr400,fr52,fr367,fr123,fr557,fr1251,fr345,fr34,fr35,fr36,fr402,fr39,fr147,fr41,fr42,fr44,fr513,fr514,fr1702,fr126],[12,23,11,4,6,7,20,6,7,2,16,2,16,4,16,6,4,16,0,6,12]⟩,⟨[fr0,fr400,fr52,fr123,fr580,fr557,fr1251,fr34,fr35,fr36,fr402,fr39,fr147,fr42,fr44,fr513,fr514,fr1703,fr1704,fr47,fr126],[12,29,29,23,1,9,86,9,3,24,3,52,32,9,6,32,0,6,7,6,40]⟩,⟨[fr0,fr123,fr557,fr1251,fr345,fr34,fr35,fr36,fr402,fr39,fr147,fr90,fr42,fr44,fr513,fr514,fr1703,fr1705,fr1706,fr47,fr126],[52,293,68,450,73,39,13,104,13,264,332,348,39,26,332,0,26,47,29,26,560]⟩,⟨[fr0,fr123,fr557,fr345,fr33,fr35,fr402,fr39,fr41,fr90,fr42,fr44,fr1707,fr1705,fr1708,fr213,fr47],[24,6,16,4,10,6,6,18,46,6,18,12,5,9,16,72,12]⟩,⟨[fr0,fr52,fr367,fr123,fr580,fr557,fr1251,fr34,fr35,fr36,fr402,fr39,fr147,fr41,fr42,fr44,fr513,fr514,fr1707,fr1709,fr126],[96,88,32,48,21,10,160,56,16,266,16,128,32,59,48,32,0,10,21,46,96]⟩,⟨[fr0,fr400,fr52,fr123,fr580,fr557,fr1251,fr33,fr34,fr35,fr36,fr402,fr39,fr90,fr42,fr44,fr513,fr514,fr1710,fr47,fr126],[12,15,23,17,7,9,46,26,9,3,24,3,32,8,9,6,26,0,7,6,28]⟩,⟨[fr289,fr65,fr170,fr567,fr27,fr67,fr375,fr1387,fr54,fr55,fr568,fr173,fr175,fr552,fr176,fr242,fr69,fr427,fr377,fr1752,fr1753,fr163,fr74],[24,72,72,41,72,24,8,24,96,48,33,33,224,4,24,32,56,12,56,24,4,27,52]⟩,⟨[fr289,fr65,fr170,fr567,fr27,fr67,fr1387,fr54,fr55,fr44,fr568,fr173,fr175,fr159,fr176,fr242,fr69,fr377,fr1752,fr1762,fr74],[11,44,44,19,44,11,10,88,20,48,19,19,176,13,10,9,44,44,22,12,44]⟩]
private theorem frk38:FQ.allOk 23 frc38=true:=by decide +kernel
@[reducible] private noncomputable def frc39:List FQ.C:=[⟨[fr0,fr837,fr375,fr1368,fr5,fr688,fr671,fr173,fr175,fr673,fr917,fr69,fr441,fr301,fr1369,fr675,fr1189,fr1182,fr26,fr126],[48,28,16,16,4,31,48,28,64,20,8,16,12,28,3,16,16,16,4,32]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr506,fr507,fr135,fr26,fr126],[24,129,908,26,460,24,164,460,51,48,140,39,348,12,128,328,12,0,24,460,258]⟩,⟨[fr284,fr0,fr238,fr208,fr1398,fr1399,fr705,fr665,fr63,fr1366,fr93,fr1400,fr1401,fr1402,fr213,fr1331,fr1403,fr1335],[1,4,1,8,1,4,2,1,4,1,2,0,1,2,12,2,8,2]⟩,⟨[fr284,fr0,fr569,fr55,fr56,fr570,fr1493,fr209,fr241,fr819,fr632,fr63,fr1494,fr1495,fr213,fr700,fr816,fr1496,fr823],[2,4,1,2,1,1,1,1,8,3,1,2,0,5,8,4,2,4,2]⟩,⟨[fr284,fr0,fr569,fr55,fr56,fr570,fr1493,fr285,fr209,fr241,fr819,fr810,fr44,fr623,fr63,fr213,fr287,fr1497,fr823],[16,16,11,8,4,11,12,12,11,32,12,4,8,25,8,4,8,32,8]⟩,⟨[fr0,fr569,fr55,fr56,fr570,fr1493,fr209,fr241,fr824,fr819,fr632,fr63,fr1494,fr1495,fr213,fr700,fr287,fr1502,fr823],[4,1,2,1,1,1,1,8,4,5,1,2,0,1,8,4,2,2,2]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr48,fr49,fr529,fr17,fr51,fr52,fr530,fr54,fr56,fr63,fr349,fr58,fr59,fr531,fr352,fr93,fr74,fr121],[1,4,4,4,1,19,6,8,13,24,2,8,15,2,2,4,4,12]⟩,⟨[fr440,fr535,fr358,fr89,fr91,fr688,fr173,fr536,fr175,fr537,fr1562,fr98,fr1563,fr538,fr69,fr539,fr540,fr328,fr1136,fr741,fr222],[5576,1256,840,5336,164,610,610,944,2584,323,671,1580,1342,800,1888,2788,0,2788,144,880,1680]⟩,⟨[fr440,fr535,fr358,fr89,fr91,fr688,fr173,fr536,fr175,fr537,fr1562,fr98,fr1563,fr538,fr100,fr69,fr539,fr540,fr328,fr773,fr222],[64,28,6,88,4,14,14,16,56,7,1,28,2,16,18,32,32,0,32,4,12]⟩,⟨[fr0,fr123,fr2,fr4,fr17,fr128,fr129,fr130,fr311,fr11,fr131,fr14,fr90,fr132,fr16,fr44,fr506,fr507,fr135,fr26,fr126],[24,129,908,26,460,24,164,460,51,48,140,39,348,12,128,328,12,0,24,460,258]⟩,⟨[fr64,fr0,fr375,fr1589,fr3,fr998,fr968,fr224,fr39,fr41,fr17,fr526,fr69,fr1428,fr1429,fr1590,fr1591,fr213,fr974,fr151],[6,12,4,1,2,5,2,16,4,17,20,6,4,0,22,12,16,28,16,4]⟩,⟨[fr284,fr1370,fr383,fr570,fr1493,fr209,fr240,fr241,fr819,fr185,fr44,fr243,fr632,fr63,fr1494,fr1495,fr745],[1,2,2,2,1,2,1,8,2,8,1,3,1,2,0,3,6]⟩,⟨[fr0,fr1,fr3,fr5,fr688,fr173,fr1624,fr673,fr674,fr917,fr69,fr539,fr540,fr854,fr839,fr1625,fr1626,fr676],[32,16,48,40,24,24,8,24,16,33,16,48,0,8,6,32,9,16]⟩,⟨[fr535,fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr917,fr69,fr539,fr540,fr854,fr839,fr1642,fr1639,fr1643,fr1644,fr676],[48,8,40,8,12,8,4,8,12,8,0,24,3,11,12,16,3,7,8]⟩,⟨[fr0,fr375,fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr917,fr262,fr69,fr1645,fr1646,fr839,fr1642,fr1643,fr1647],[240,80,80,160,80,72,140,40,80,150,48,80,15,45,20,120,30,38]⟩,⟨[fr688,fr906,fr177,fr854,fr1674,fr1675,fr1676,fr1677,fr1678],[8,2,6,4,1,8,1,8,16]⟩,⟨[fr0,fr375,fr1,fr3,fr5,fr688,fr1624,fr674,fr917,fr69,fr854,fr1679,fr1676,fr1680,fr839,fr728,fr1643,fr1647],[1848,616,616,1232,1270,300,308,616,1155,616,693,54,99,78,847,1078,693,193]⟩,⟨[fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr917,fr854,fr1679,fr1676,fr1680,fr839,fr395,fr1639,fr1643,fr1647,fr676],[616,3080,1270,300,616,308,616,1155,231,54,99,78,385,616,1232,231,193,616]⟩,⟨[fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr917,fr69,fr854,fr1679,fr1676,fr1680,fr839,fr343,fr1639,fr1643,fr1647],[616,3080,1270,300,616,308,616,1155,616,231,54,99,78,385,616,1848,231,193]⟩,⟨[fr0,fr1,fr3,fr173,fr1624,fr674,fr69,fr539,fr540,fr854,fr1681,fr1682,fr1679,fr1680,fr839,fr1683,fr1625,fr1684,fr676],[32,16,48,24,8,16,16,48,0,14,72,53,8,3,6,112,56,35,16]⟩,⟨[fr0,fr1,fr3,fr688,fr173,fr1624,fr673,fr674,fr69,fr539,fr540,fr854,fr1679,fr1685,fr1676,fr1686,fr1639,fr1643,fr676],[132,200,868,8,233,100,3632,200,200,632,0,425,100,1225,176,576,268,425,200]⟩,⟨[fr535,fr1,fr3,fr173,fr1624,fr674,fr262,fr69,fr854,fr1681,fr1682,fr1679,fr1687,fr839,fr1639,fr1643,fr1647,fr676],[12,8,40,8,4,8,12,8,3,30,16,4,16,5,16,3,43,8]⟩,⟨[fr0,fr375,fr1,fr3,fr688,fr173,fr1624,fr674,fr262,fr69,fr854,fr1645,fr1681,fr1682,fr1679,fr1694,fr839,fr1647],[120,40,40,80,152,70,20,40,728,40,45,80,150,80,20,820,55,108]⟩,⟨[fr0,fr375,fr1,fr3,fr688,fr173,fr1624,fr673,fr674,fr69,fr854,fr1681,fr1675,fr1695,fr839,fr1625,fr1684,fr1642],[528,176,176,352,612,308,88,144,176,176,75,624,348,160,155,300,104,1240]⟩,⟨[fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr262,fr69,fr1696,fr854,fr1681,fr1697,fr839,fr1639,fr1643,fr1647,fr676],[40,200,160,36,40,20,40,24,40,60,15,30,120,25,80,15,19,40]⟩,⟨[fr1,fr3,fr5,fr173,fr1624,fr674,fr917,fr69,fr539,fr540,fr854,fr1698,fr839,fr1642,fr1639,fr1643,fr1647,fr676],[4,20,4,4,2,4,6,4,0,12,3,6,7,6,8,3,1,4]⟩,⟨[fr0,fr375,fr1,fr3,fr5,fr688,fr173,fr1624,fr674,fr917,fr262,fr69,fr854,fr1700,fr839,fr1684,fr1642,fr1647],[240,80,80,160,80,72,140,40,80,150,48,80,90,45,110,15,120,68]⟩,⟨[fr0,fr535,fr1,fr3,fr5,fr688,fr671,fr173,fr175,fr1624,fr673,fr674,fr917,fr69,fr539,fr540,fr735,fr676],[4,5,2,6,5,3,4,3,8,1,3,2,3,2,1,0,2,2]⟩,⟨[fr0,fr837,fr171,fr375,fr688,fr671,fr173,fr906,fr175,fr673,fr674,fr177,fr917,fr69,fr539,fr540,fr608,fr1733,fr997],[4,3,4,2,3,4,3,1,8,2,8,3,1,2,1,0,2,4,2]⟩]
private theorem frk39:FQ.allOk 20 frc39=true:=by decide +kernel
@[reducible] private noncomputable def frc40:List FQ.C:=[⟨[fr408,fr213,fr410],[1,1,2]⟩]
private theorem frk40:FQ.allOk 2 frc40=true:=by decide +kernel
@[reducible] private noncomputable def frc41:List FQ.C:=[⟨[fr103,fr0,fr400,fr724,fr3,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr357,fr39,fr42,fr149,fr44,fr213,fr1504,fr47],[22,44,26,5,32,6,26,11,16,26,11,88,34,28,33,6,22,28,93,22]⟩,⟨[fr103,fr0,fr400,fr367,fr724,fr3,fr5,fr557,fr955,fr34,fr35,fr110,fr357,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr1173],[6,18,6,6,1,2,2,6,3,6,3,24,10,8,25,9,2,6,0,4,18]⟩,⟨[fr0,fr555,fr40,fr516,fr2,fr5,fr556,fr7,fr8,fr9,fr10,fr517,fr11,fr12,fr13,fr15,fr16,fr17,fr504,fr505,fr26,fr126],[4,1,25,6,8,8,1,4,1,2,8,12,10,4,2,2,6,4,8,0,4,12]⟩,⟨[fr0,fr555,fr40,fr516,fr2,fr5,fr556,fr952,fr7,fr8,fr9,fr277,fr517,fr11,fr13,fr15,fr16,fr17,fr504,fr505,fr126],[4,3,19,6,8,8,3,4,4,3,2,8,16,10,2,2,6,4,12,0,12]⟩,⟨[fr103,fr0,fr400,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr357,fr39,fr42,fr149,fr44,fr513,fr514,fr126],[4,12,7,53,4,16,18,7,2,12,7,2,16,40,22,6,18,4,26,0,32]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr0,fr404,fr555,fr1,fr2,fr3,fr5,fr556,fr7,fr8,fr9,fr277,fr1148,fr11,fr13,fr15,fr17,fr504,fr505,fr301,fr18,fr142],[6,48,18,5,180,10,27,8,6,8,31,40,5,48,17,3,62,27,0,24,14,121]⟩,⟨[fr0,fr417,fr400,fr367,fr1,fr3,fr5,fr557,fr33,fr34,fr35,fr36,fr402,fr38,fr39,fr41,fr42,fr43,fr44,fr513,fr514,fr301,fr307],[24,12,34,8,11,22,26,20,24,20,16,56,7,24,36,55,12,12,32,18,0,6,32]⟩,⟨[fr0,fr555,fr1,fr2,fr3,fr5,fr20,fr556,fr7,fr8,fr9,fr21,fr22,fr12,fr13,fr14,fr15,fr17,fr504,fr505,fr26],[8,2,3,16,6,2,16,2,8,2,4,16,4,7,4,15,4,8,4,0,2]⟩,⟨[fr0,fr555,fr138,fr123,fr457,fr2,fr556,fr952,fr7,fr8,fr9,fr277,fr11,fr573,fr13,fr90,fr15,fr17,fr504,fr505,fr18,fr126],[82,60,6,155,41,200,60,398,82,60,47,164,208,190,38,152,41,94,240,0,6,228]⟩,⟨[fr659,fr0,fr1167,fr660,fr67,fr383,fr661,fr662,fr663,fr285,fr209,fr705,fr665,fr90,fr69,fr63,fr1494,fr1495,fr432,fr666],[1,12,2,5,1,4,2,7,2,12,7,1,4,3,8,4,6,0,4,4]⟩,⟨[fr659,fr0,fr1167,fr67,fr383,fr662,fr663,fr209,fr705,fr665,fr69,fr1366,fr63,fr1494,fr1495,fr432,fr1564,fr213,fr700,fr1168,fr126],[1,42,8,1,14,8,9,8,14,9,36,1,14,0,41,18,8,66,24,14,18]⟩,⟨[fr659,fr0,fr1167,fr67,fr383,fr661,fr662,fr663,fr209,fr665,fr90,fr69,fr1366,fr63,fr1494,fr1495,fr432,fr46,fr213,fr700,fr1168,fr126],[1,42,12,1,14,2,12,7,12,9,14,28,5,14,0,29,14,6,50,8,14,10]⟩,⟨[fr659,fr0,fr1167,fr67,fr383,fr661,fr662,fr663,fr209,fr705,fr665,fr90,fr69,fr63,fr1494,fr1495,fr432,fr1571,fr213,fr700,fr1168,fr126],[1,42,7,1,14,2,12,7,12,11,9,8,28,14,0,29,14,5,50,8,14,10]⟩,⟨[fr103,fr0,fr966,fr400,fr85,fr367,fr724,fr3,fr557,fr33,fr34,fr35,fr110,fr39,fr41,fr90,fr42,fr44,fr513,fr514,fr1575],[1,12,2,5,1,4,4,8,7,12,7,2,16,1,20,3,6,4,6,0,8]⟩,⟨[fr103,fr0,fr375,fr724,fr3,fr1281,fr1255,fr968,fr969,fr39,fr41,fr20,fr44,fr526,fr69,fr1428,fr1429,fr369,fr213,fr974,fr151,fr1588],[6,12,4,4,14,3,5,2,16,4,17,4,4,6,4,0,22,6,28,16,4,16]⟩,⟨[fr103,fr0,fr375,fr3,fr1255,fr1613,fr968,fr969,fr72,fr41,fr526,fr69,fr1428,fr1429,fr369,fr1614,fr1615,fr1616,fr1617,fr213,fr974,fr151],[2,12,4,54,33,5,2,16,108,21,6,4,0,22,54,16,28,4,32,28,80,4]⟩,⟨[fr103,fr0,fr375,fr3,fr1281,fr1255,fr968,fr969,fr72,fr41,fr526,fr69,fr1428,fr1429,fr369,fr1614,fr1615,fr1618,fr1619,fr213,fr974,fr151],[2,12,4,22,11,17,2,16,44,5,6,4,0,22,22,16,28,16,12,28,16,4]⟩,⟨[fr103,fr0,fr375,fr724,fr3,fr1281,fr1255,fr968,fr969,fr72,fr41,fr90,fr20,fr526,fr149,fr69,fr1428,fr1429,fr369,fr213,fr974,fr731],[2,12,4,4,14,3,5,2,16,12,17,4,8,6,8,4,0,22,6,28,16,20]⟩,⟨[fr0,fr1147,fr40,fr516,fr2,fr5,fr20,fr556,fr7,fr8,fr9,fr10,fr11,fr13,fr14,fr15,fr17,fr504,fr505,fr301,fr26,fr126],[4,1,17,5,8,11,16,1,4,1,2,8,13,2,1,2,4,2,0,1,3,10]⟩,⟨[fr103,fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr956,fr126],[1,24,14,21,8,6,3,14,4,24,14,4,11,26,7,12,10,8,12,0,32,12]⟩,⟨[fr103,fr0,fr966,fr367,fr356,fr5,fr557,fr955,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr152,fr1713,fr126],[1,24,14,8,6,3,14,4,14,4,32,11,26,7,12,10,8,0,12,3,24,12]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr1719,fr126],[12,7,11,4,3,1,7,2,12,7,2,16,5,13,4,6,6,4,6,0,2,6]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr1735,fr992,fr126],[48,24,36,12,9,24,5,48,24,6,48,12,39,10,18,18,12,28,0,4,12,18]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr513,fr514,fr397,fr1737,fr992,fr126],[48,24,36,12,9,24,5,48,24,6,48,12,39,10,18,18,28,0,12,4,12,18]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr513,fr514,fr1316,fr992,fr126],[8,4,7,2,2,1,4,1,8,4,1,8,3,6,2,3,3,5,0,2,2,4]⟩,⟨[fr0,fr966,fr52,fr356,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr846,fr1737,fr992,fr126],[48,24,36,9,24,5,48,24,6,48,12,39,10,18,18,12,28,0,12,4,12,18]⟩,⟨[fr0,fr966,fr52,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr513,fr514,fr846,fr397,fr992,fr126],[8,4,7,2,1,4,1,8,4,1,8,3,6,2,3,3,5,0,2,2,2,4]⟩,⟨[fr0,fr966,fr52,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr395,fr992,fr126],[8,4,7,2,1,4,1,8,4,1,8,3,6,2,3,3,2,5,0,2,2,4]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr515,fr1743,fr997,fr126],[8,6,8,4,1,6,1,8,6,2,16,4,15,6,4,4,2,0,2,4,4,2]⟩,⟨[fr0,fr966,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr513,fr514,fr515,fr397,fr1286,fr992,fr126],[16,8,4,4,2,8,2,16,8,2,16,6,19,6,6,10,0,4,4,7,4,8]⟩,⟨[fr0,fr966,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr515,fr846,fr1286,fr992,fr126],[16,8,4,2,8,2,16,8,2,16,6,19,6,6,4,10,0,4,4,7,4,8]⟩]
private theorem frk41:FQ.allOk 22 frc41=true:=by decide +kernel
@[reducible] private noncomputable def frc42:List FQ.C:=[⟨[fr122,fr0,fr78,fr115,fr457,fr2,fr3,fr1507,fr129,fr1508,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr1522,fr1527,fr213,fr1509,fr584,fr1520,fr1525,fr1521,fr117,fr26],[738,990,462,462,66,132,132,231,660,792,33,715,33,638,1320,0,2640,90,462,3531,2541,792,220,276,231,462,1256]⟩,⟨[fr122,fr0,fr1506,fr78,fr115,fr457,fr2,fr3,fr1507,fr129,fr131,fr14,fr90,fr44,fr506,fr507,fr1528,fr1529,fr213,fr1509,fr1530,fr584,fr1520,fr1525,fr1521,fr117,fr26],[312,270,126,126,126,18,36,36,63,6,9,21,9,360,0,720,123,116,963,693,462,216,2,63,63,126,130]⟩,⟨[fr0,fr78,fr115,fr457,fr2,fr3,fr1507,fr129,fr131,fr14,fr90,fr44,fr506,fr507,fr1528,fr1522,fr1551,fr1552,fr213,fr1509,fr1530,fr584,fr1524,fr1520,fr1525,fr1521,fr117],[180,84,84,12,24,24,42,4,6,14,6,240,0,480,115,134,532,308,642,462,374,144,232,156,109,42,84]⟩,⟨[fr122,fr0,fr1506,fr78,fr79,fr115,fr457,fr2,fr3,fr1507,fr129,fr11,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr1553,fr213,fr1509,fr584,fr1520,fr1525,fr117,fr26],[27,174,84,84,21,84,6,12,12,42,123,123,3,128,24,121,246,0,471,120,678,504,156,41,42,84,367]⟩,⟨[fr122,fr0,fr1506,fr78,fr79,fr115,fr457,fr2,fr3,fr1507,fr129,fr21,fr1508,fr11,fr131,fr14,fr90,fr44,fr506,fr507,fr213,fr1509,fr584,fr1524,fr1554,fr117,fr26],[66,174,84,84,21,84,6,12,12,42,2,972,240,648,3,7,24,246,0,471,678,504,156,242,39,84,6]⟩,⟨[fr122,fr0,fr1506,fr78,fr79,fr115,fr457,fr2,fr3,fr1507,fr129,fr21,fr1508,fr131,fr14,fr90,fr431,fr44,fr506,fr507,fr213,fr1509,fr1530,fr584,fr1555,fr117,fr26],[105,174,84,84,21,84,6,12,12,42,123,504,201,3,128,24,121,246,0,471,678,504,39,156,43,84,127]⟩,⟨[fr122,fr0,fr1506,fr78,fr79,fr115,fr457,fr2,fr3,fr1507,fr129,fr21,fr309,fr11,fr131,fr14,fr90,fr132,fr44,fr506,fr507,fr135,fr213,fr1509,fr657,fr117,fr26],[8,16,8,8,2,8,9,24,18,3,8,36,44,4,2,39,8,12,16,0,42,2,50,34,44,8,8]⟩,⟨[fr75,fr76,fr77,fr106,fr78,fr79,fr53,fr116,fr54,fr55,fr56,fr560,fr34,fr80,fr36,fr81,fr38,fr59,fr40,fr82,fr61,fr42,fr83,fr44,fr513,fr514],[1,4,4,3,4,1,3,1,8,8,3,3,3,4,12,4,4,3,2,2,12,2,2,8,2,0]⟩,⟨[fr0,fr1711,fr437,fr107,fr108,fr516,fr2,fr5,fr923,fr952,fr7,fr8,fr9,fr277,fr1712,fr11,fr14,fr15,fr16,fr17,fr504,fr505,fr301,fr18,fr439,fr126],[20,27,18,18,18,23,64,28,17,18,20,17,17,56,5,54,17,19,27,34,19,0,18,8,18,46]⟩]
private theorem frk42:FQ.allOk 25 frc42=true:=by decide +kernel
@[reducible] private noncomputable def frc43:List FQ.C:=[⟨[fr0,fr1629,fr89,fr1630,fr979,fr980,fr1567,fr1568,fr1631,fr1632],[4,1,1,1,4,1,4,0,4,4]⟩]
private theorem frk43:FQ.allOk 12 frc43=true:=by decide +kernel
@[reducible] private noncomputable def frc44:List FQ.C:=[⟨[fr1,fr1660,fr1661,fr1662,fr1663,fr1664,fr1665],[8,8,8,1,7,1,16]⟩,⟨[fr0,fr1723,fr801,fr1724,fr5,fr959,fr803,fr804,fr1725,fr1584,fr1585,fr704,fr964,fr992,fr121],[4,1,1,1,1,1,4,1,1,4,0,2,1,4,2]⟩,⟨[fr0,fr1723,fr801,fr1724,fr959,fr803,fr804,fr1730,fr1584,fr1585,fr608,fr1731,fr1732,fr964,fr992,fr121],[12,3,2,2,3,12,3,1,11,0,4,2,2,2,12,4]⟩,⟨[fr0,fr1723,fr801,fr1724,fr5,fr959,fr803,fr804,fr1725,fr1584,fr1585,fr704,fr964,fr992,fr121],[4,1,1,1,1,1,4,1,1,4,0,2,1,4,2]⟩,⟨[fr0,fr1723,fr801,fr1724,fr5,fr959,fr803,fr804,fr1725,fr1584,fr1585,fr704,fr964,fr992,fr121],[4,1,1,1,1,1,4,1,1,4,0,2,1,4,2]⟩,⟨[fr0,fr1723,fr801,fr1724,fr5,fr959,fr803,fr804,fr1725,fr1584,fr1585,fr704,fr964,fr992,fr121],[4,1,1,1,1,1,4,1,1,4,0,2,1,4,2]⟩,⟨[fr358,fr89,fr91,fr93,fr94,fr95,fr96,fr52,fr99,fr100,fr327,fr372,fr102,fr207,fr222],[3,44,2,28,8,28,3,6,8,9,12,8,16,16,6]⟩]
private theorem frk44:FQ.allOk 16 frc44=true:=by decide +kernel
@[reducible] private noncomputable def frc45:List FQ.C:=[⟨[fr1370,fr383,fr570,fr1493,fr209,fr240,fr241,fr819,fr185,fr44,fr243,fr632,fr63,fr1494,fr1495,fr469,fr1734,fr997,fr657],[3,6,6,4,6,3,24,6,24,8,9,9,6,0,7,18,4,18,3]⟩,⟨[fr1370,fr383,fr570,fr1493,fr209,fr240,fr241,fr819,fr185,fr44,fr243,fr632,fr1494,fr1495,fr888,fr773,fr1736,fr997,fr657],[3,6,6,4,6,3,24,6,24,8,9,9,0,7,6,18,4,18,3]⟩,⟨[fr1370,fr570,fr1493,fr209,fr240,fr241,fr819,fr185,fr44,fr243,fr632,fr63,fr1494,fr1495,fr332,fr773,fr1736,fr997,fr657],[3,6,4,6,3,24,6,24,8,9,9,6,0,7,6,18,4,18,3]⟩,⟨[fr284,fr1370,fr383,fr570,fr1493,fr209,fr240,fr241,fr819,fr185,fr44,fr243,fr632,fr63,fr1494,fr1495,fr745],[1,2,2,2,1,2,1,8,2,8,1,3,1,2,0,3,6]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63],[1,4,4,4,1,3,2,8,4,5,2,8,3,8,2,8,2,4]⟩,⟨[fr48,fr49,fr50,fr17,fr51,fr52,fr346,fr54,fr57,fr58,fr59,fr40,fr60,fr61,fr62,fr63,fr74,fr121],[2,8,8,8,2,16,1,16,4,16,6,11,4,11,4,8,10,2]⟩,⟨[fr1754,fr411,fr1755,fr1756,fr44,fr1580,fr496,fr1757,fr604,fr1758,fr1759,fr1415,fr327,fr767,fr102,fr1760,fr1761,fr291,fr207],[6,24,24,17,24,6,8,9,9,32,4,6,2,12,8,8,4,15,16]⟩,⟨[fr48,fr49,fr529,fr17,fr51,fr52,fr530,fr54,fr56,fr63,fr349,fr58,fr59,fr531,fr352,fr93,fr74,fr121],[1,4,4,4,1,19,6,8,13,24,2,8,15,2,2,4,4,12]⟩]
private theorem frk45:FQ.allOk 20 frc45=true:=by decide +kernel
@[reducible] private noncomputable def frc46:List FQ.C:=[⟨[fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr42,fr149,fr44,fr513,fr514,fr1744,fr992,fr126],[8,4,7,2,2,1,4,1,8,4,1,8,3,6,3,3,2,5,0,2,2,4]⟩,⟨[fr0,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr992,fr1745,fr126],[8,7,2,2,1,4,1,8,4,1,8,3,6,2,3,3,2,5,0,2,4,4]⟩,⟨[fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr992,fr1746],[8,4,7,2,2,1,4,1,8,4,1,8,3,6,2,3,3,2,5,0,2,4]⟩,⟨[fr103,fr0,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr20,fr42,fr149,fr44,fr513,fr514,fr1010,fr126],[1,24,14,73,8,6,3,14,4,24,14,4,32,11,7,12,10,8,12,0,26,12]⟩,⟨[fr103,fr966,fr52,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr730,fr126],[1,14,21,8,6,3,14,4,24,14,4,32,11,26,7,12,10,8,12,0,24,12]⟩,⟨[fr103,fr0,fr966,fr367,fr356,fr5,fr557,fr955,fr33,fr34,fr35,fr110,fr39,fr41,fr20,fr42,fr149,fr44,fr513,fr514,fr307,fr126],[1,24,14,8,6,3,14,4,24,14,4,32,11,26,7,12,10,8,12,0,21,12]⟩,⟨[fr64,fr65,fr66,fr27,fr67,fr53,fr54,fr55,fr68,fr56,fr69,fr57,fr70,fr71,fr72,fr40,fr60,fr61,fr62,fr73,fr63,fr74],[8,32,32,32,8,21,108,42,2,4,108,32,108,23,16,66,24,89,16,8,64,8]⟩,⟨[fr391,fr1114,fr392,fr20,fr171,fr375,fr551,fr56,fr44,fr681,fr173,fr174,fr175,fr1390,fr159,fr176,fr177,fr161,fr69,fr427,fr74,fr121],[6,4,6,6,16,2,5,4,4,2,2,1,8,1,6,3,3,6,2,1,3,10]⟩]
private theorem frk46:FQ.allOk 22 frc46=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 19000
private theorem oddGap64 (x n:ℤ):x≤n∨n+1≤x:=by omega
/- The residue-one branch uses the bounds from the earlier grade
    together with integer splits on linear forms in the local orders. -/
set_option maxHeartbeats 84000000 in
theorem treeOddNq64 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusex0:0≤ exc)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (xrOdd:0≤rB-1)
 (first63:0≤5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w)
 (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB):
 0≤8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc:=by
 by_contra! bad62
 rcases a8 with a8|a8
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases c0 with c0|c0
   ·rcases Q9 with Q9|Q9
    ·rcases v with v|v
     ·rcases C with C|C
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 0 ⟨C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
       ·exact FQ.f22 frk1 0 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x,trivial⟩
       ·rcases oddGap64 (l) (1) with stepO0|stepO0
        ·exact FQ.f22 frk1 1 ⟨C,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
        ·exact FQ.f21 frk2 0 ⟨C,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 1 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
       ·exact FQ.f22 frk1 2 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
       ·exact FQ.f24 frk3 0 ⟨A,C,E,G,I,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,v,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f21 frk2 1 ⟨A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v,trivial⟩
      ·exact FQ.f17 frk4 0 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
      ·rcases U4 with U4|U4
       ·rcases B with B|B|B
        ·exact FQ.f25 frk5 0 ⟨A,B,E,F,G,I,Q9,U,U4,V,W,a0,a8,b8,bad62,c,d9,e2,h,n,p,plusex0,score62,v,trivial⟩
        ·exact FQ.f25 frk5 1 ⟨A,B.1,B.2,E,G,I,Q9,U,U4,V,W,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,score62,v,trivial⟩
        ·exact FQ.f25 frk5 2 ⟨A,B.1,B.2,E,G,I,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,v,x,trivial⟩
       ·exact FQ.f24 frk3 1 ⟨A,E,G,I,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,score62,v,xrOdd,trivial⟩
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f23 frk6 0 ⟨A,C,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,h,n,old62,plusex0,q3,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk6 1 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·exact FQ.f24 frk3 2 ⟨A,C,I,M,U4,V,W,a8,b1,b3,b8,bad62,c,d9,h,h3,n,old62,p,plusex0,q3,score62,stepO0,v,x,trivial⟩
          ·exact FQ.f24 frk3 3 ⟨A,C,I,Q9,V,Xh,a5,a8,b1,b3,b8,bad62,c,d9,h,h3,n,old62,plusex0,q3,stepO0,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f23 frk6 2 ⟨A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk6 3 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (d) (-1) with stepO0|stepO0
          ·exact FQ.f24 frk3 4 ⟨A,C,E,G,I,Q9,U,a5,a8,b3,b8,bad62,c,d9,e7,h,n,plusex0,pluspolar62,stepO0,v,x,xrOdd,trivial⟩
          ·rcases oddGap64 (i) (0) with stepO1|stepO1
           ·rcases oddGap64 (4*d-1*z+i+y) (0) with stepO2|stepO2
            ·rcases oddGap64 (2*o+y) (1) with stepO3|stepO3
             ·rcases oddGap64 (o-2*P) (-1) with stepO4|stepO4
              ·exact FQ.f24 frk3 5 ⟨A,C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO4,v,trivial⟩
              ·rcases oddGap64 (z-1*i-1*y-4*P) (0) with stepO5|stepO5
               ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO6|stepO6
                ·exact FQ.f24 frk3 6 ⟨A,C,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO1,stepO5,stepO6,v,x,trivial⟩
                ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (0) with stepO7|stepO7
                 ·rcases oddGap64 (s) (0) with stepO8|stepO8
                  ·exact FQ.f20 frk0 2 ⟨E,G,U,V,a5,bad62,c,d9,n,p,plusex0,score62,stepO1,stepO4,stepO8,v,x,trivial⟩
                  ·rcases oddGap64 (2*m+y-4*P-4*rB) (-2) with stepO9|stepO9
                   ·exact FQ.f24 frk3 7 ⟨A,E,G,U,V,W,a5,a8,b8,bad62,c,d9,n,p,plusex0,score62,stepO1,stepO4,stepO8,stepO9,v,trivial⟩
                   ·rcases oddGap64 (l) (0) with stepO10|stepO10
                    ·rcases oddGap64 (2*a-1*o+4*R-2*g+2*yr) (0) with stepO11|stepO11
                     ·rcases oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (1) with stepO12|stepO12
                      ·exact FQ.f23 frk6 4 ⟨E,G,L,U,a5,a8,b8,bad62,c,h,n,p,plusex0,stepO10,stepO12,stepO2,stepO4,stepO9,v,x,xrOdd,trivial⟩
                      ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO13|stepO13
                       ·rcases oddGap64 (8*R-4*g+4*yr+y) (-4) with stepO14|stepO14
                        ·exact FQ.f16 frk7 0 ⟨A,bad62,h,stepO1,stepO10,stepO13,stepO14,stepO3,trivial⟩
                        ·rcases oddGap64 (2*l+8*R-4*g+4*yr+y) (-4) with stepO15|stepO15
                         ·exact FQ.f16 frk7 1 ⟨bad62,h,stepO11,stepO13,stepO14,stepO15,trivial⟩
                         ·rcases oddGap64 (R+zz) (0) with stepO16|stepO16
                          ·rcases oddGap64 (w+zz-4*exc) (-2) with stepO17|stepO17
                           ·exact FQ.f24 frk3 8 ⟨A,E,G,I,U,V,a5,a8,b8,bad62,c,d9,n,p,pluspolar62,score62,stepO1,stepO11,stepO12,stepO17,stepO5,v,x,xrOdd,trivial⟩
                           ·rcases oddGap64 (5*s-12*exc) (4) with stepO18|stepO18
                            ·exact FQ.f16 frk7 2 ⟨V,a5,bad62,c,d9,p,score62,stepO1,stepO10,stepO16,stepO17,stepO18,stepO8,x,trivial⟩
                            ·rcases oddGap64 (π₀+2*y-8*P-14*rB+14*exc) (-9) with stepO19|stepO19
                             ·rcases oddGap64 (5*s-11*P-12*exc) (4) with stepO20|stepO20
                              ·exact FQ.f19 frk8 0 ⟨L,a5,b8,bad62,c,d9,h,stepO0,stepO10,stepO16,stepO17,stepO18,stepO19,stepO20,stepO3,stepO4,stepO9,xrOdd,trivial⟩
                              ·rcases oddGap64 (yr-2*zz) (0) with stepO21|stepO21
                               ·rcases oddGap64 (w+zz-4*P-4*exc) (-1) with stepO22|stepO22
                                ·rcases oddGap64 (k) (1) with stepO23|stepO23
                                 ·exact FQ.f22 frk1 3 ⟨E,V,a5,c,d9,h,pluspolar62,score62,stepO1,stepO11,stepO12,stepO15,stepO18,stepO2,stepO20,stepO21,stepO22,stepO23,stepO4,stepO7,stepO8,xrOdd,trivial⟩
                                 ·exact FQ.f22 frk1 4 ⟨E,G,I,L,U,a5,a8,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO10,stepO14,stepO16,stepO21,stepO23,stepO5,v,x,trivial⟩
                                ·exact FQ.f20 frk0 3 ⟨A,I,V,a5,a8,b8,bad62,c,d9,h,plusex0,score62,stepO10,stepO12,stepO16,stepO22,stepO5,stepO9,x,xrOdd,trivial⟩
                               ·exact FQ.f13 frk9 0 ⟨A,E,G,I,pluspolar62,stepO1,stepO11,stepO12,stepO14,stepO21,stepO5,stepO9,xrOdd,trivial⟩
                             ·exact FQ.f21 frk2 2 ⟨I,a5,a8,b8,bad62,c,h,n,stepO1,stepO10,stepO14,stepO16,stepO17,stepO18,stepO19,stepO2,stepO5,x,xrOdd,trivial⟩
                          ·exact FQ.f24 frk3 9 ⟨A,C,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,plusex0,score62,stepO10,stepO12,stepO16,stepO5,stepO9,v,x,xrOdd,trivial⟩
                       ·exact FQ.f22 frk1 5 ⟨A,C,E,G,I,U,a5,a8,b3,b8,c,plusex0,pluspolar62,stepO12,stepO13,stepO5,stepO9,v,x,xrOdd,trivial⟩
                     ·exact FQ.f23 frk6 5 ⟨A,E,G,I,L,U,a5,a8,b8,bad62,c,d9,h,n,plusex0,stepO11,stepO5,stepO8,stepO9,v,x,xrOdd,trivial⟩
                    ·exact FQ.f16 frk7 3 ⟨A,C,I,a8,b3,b8,n,pluspolar62,stepO1,stepO10,stepO2,stepO3,stepO5,stepO9,x,xrOdd,trivial⟩
                 ·exact FQ.f24 frk3 10 ⟨C,G,Q9,U,a5,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,stepO0,stepO2,stepO3,stepO6,stepO7,v,x,xrOdd,trivial⟩
               ·exact FQ.f24 frk3 11 ⟨A,C,E,G,U,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO5,v,x,trivial⟩
             ·exact FQ.f24 frk3 12 ⟨C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO3,v,x,trivial⟩
            ·exact FQ.f25 frk5 3 ⟨C,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,xrOdd,trivial⟩
           ·exact FQ.f24 frk3 13 ⟨C,E,G,Q9,U,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,stepO1,v,x,xrOdd,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f21 frk2 3 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
        ·exact FQ.f20 frk0 4 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd,trivial⟩
        ·rcases oddGap64 (T) (-1) with stepO0|stepO0
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
          ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO2|stepO2
           ·exact FQ.f23 frk6 6 ⟨C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c3,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO2,x,trivial⟩
           ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (0) with stepO3|stepO3
            ·rcases oddGap64 (a) (1) with stepO4|stepO4
             ·rcases oddGap64 (l) (1) with stepO5|stepO5
              ·rcases oddGap64 (w) (-1) with stepO6|stepO6
               ·exact FQ.f23 frk6 7 ⟨C,U4,V,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,h3,plusex0,pluspolar62,q,q3,score62,stepO2,stepO6,x,trivial⟩
               ·rcases oddGap64 (i) (0) with stepO7|stepO7
                ·exact FQ.f23 frk6 8 ⟨C,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO2,stepO4,stepO6,stepO7,x,trivial⟩
                ·exact FQ.f20 frk0 5 ⟨W,a7,a8,b8,bad62,c,c0,c1,c3,h,h3,p,plusex0,pluspolar62,q,q3,stepO4,stepO5,stepO6,stepO7,x,trivial⟩
              ·exact FQ.f23 frk6 9 ⟨C,V,W,a7,a8,b3,b8,bad62,c,c0,c1,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,stepO3,stepO4,stepO5,x,trivial⟩
             ·exact FQ.f23 frk6 10 ⟨C,V,W,a5,a7,a8,b3,b8,bad62,c,c1,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO2,stepO4,x,trivial⟩
            ·exact FQ.f16 frk7 4 ⟨bad62,first63,n,stepO1,stepO3,trivial⟩
          ·exact FQ.f23 frk6 11 ⟨C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c3,first63,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,stepO1,x,trivial⟩
         ·exact FQ.f23 frk6 12 ⟨C,U4,V,W,a5,a7,a8,b3,b8,bad62,c,c1,c3,d9,first63,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f23 frk6 13 ⟨A,C,I,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd,trivial⟩
         ·exact FQ.f21 frk2 4 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd,trivial⟩
         ·exact FQ.f20 frk0 6 ⟨C,L,Q9,U4,a5,a8,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f24 frk3 14 ⟨A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
         ·exact FQ.f21 frk2 5 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd,trivial⟩
         ·exact FQ.f24 frk3 15 ⟨A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f22 frk1 6 ⟨C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,e2,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
        ·exact FQ.f18 frk10 0 ⟨L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,x,xrOdd,trivial⟩
        ·exact FQ.f22 frk1 7 ⟨C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f20 frk0 7 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
      ·exact FQ.f16 frk7 5 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
      ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
       ·rcases oddGap64 (b) (0) with stepO1|stepO1
        ·rcases oddGap64 (g₁) (0) with stepO2|stepO2
         ·rcases oddGap64 (yy) (0) with stepO3|stepO3
          ·rcases oddGap64 (exc) (0) with stepO4|stepO4
           ·rcases oddGap64 (d+P) (0) with stepO5|stepO5
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO6|stepO6
             ·exact FQ.f15 frk11 0 ⟨bad62,h,n,stepO6,trivial⟩
             ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (-1) with stepO7|stepO7
              ·exact FQ.f22 frk1 8 ⟨A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,h,h3,p,plusex0,score62,stepO6,stepO7,x,trivial⟩
              ·rcases oddGap64 (o) (-1) with stepO8|stepO8
               ·exact FQ.f22 frk1 9 ⟨A,C,E,G,I,V,a5,a8,b8,bad62,c,d9,e2,first63,plusex0,stepO6,stepO7,stepO8,x,trivial⟩
               ·rcases oddGap64 (s) (0) with stepO9|stepO9
                ·exact FQ.f20 frk0 8 ⟨C,E,G,M,V,a5,bad62,c,d9,e2,first63,n,p,plusex0,score62,stepO6,stepO8,stepO9,x,trivial⟩
                ·rcases oddGap64 (i) (0) with stepO10|stepO10
                 ·exact FQ.f22 frk1 10 ⟨A,C,E,G,I,V,a5,a8,b8,bad62,c,first63,h3,plusex0,stepO10,stepO6,stepO7,stepO9,x,trivial⟩
                 ·exact FQ.f21 frk2 6 ⟨C,E,G,V,a5,a8,b8,bad62,c,e2,first63,h3,plusex0,stepO10,stepO6,stepO7,stepO8,x,trivial⟩
            ·exact FQ.f22 frk1 11 ⟨A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO5,trivial⟩
           ·exact FQ.f22 frk1 12 ⟨A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,score62,stepO4,x,trivial⟩
          ·exact FQ.f22 frk1 13 ⟨A,C,E,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO3,x,trivial⟩
         ·exact FQ.f22 frk1 14 ⟨A,C,E,G,I,M,V,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO2,x,trivial⟩
        ·exact FQ.f22 frk1 15 ⟨A,C,E,G,I,M,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,n,p,plusex0,score62,stepO1,x,trivial⟩
       ·exact FQ.f22 frk1 16 ⟨A,C,E,G,I,M,V,a5,a8,b8,bad62,c,d9,e2,first63,h,h3,p,plusex0,score62,stepO0,x,trivial⟩
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f20 frk0 9 ⟨C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
         ·exact FQ.f22 frk1 17 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x,trivial⟩
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
          ·exact FQ.f15 frk11 1 ⟨bad62,h,n,stepO0,trivial⟩
          ·exact FQ.f22 frk1 18 ⟨C,F,Q9,U4,W,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,e7,h,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f23 frk6 14 ⟨C,D,E,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v,trivial⟩
         ·exact FQ.f22 frk1 19 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x,trivial⟩
         ·rcases oddGap64 (d) (-1) with stepO0|stepO0
          ·exact FQ.f4 frk12 0 ⟨D,e2,e7,pluspolar62,stepO0,trivial⟩
          ·exact FQ.f24 frk3 16 ⟨C,E,G,Q9,U,U4,W,a5,a8,b3,b8,bad62,c,c3,e2,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f19 frk8 1 ⟨C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f21 frk2 7 ⟨C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f24 frk3 17 ⟨C,D,E,F,G,M,Q9,U4,V,W,a0,a5,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f15 frk11 2 ⟨L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd,trivial⟩
       ·exact FQ.f17 frk4 1 ⟨L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c1,d9,first63,h,p,plusex0,xrOdd,trivial⟩
       ·rcases v with v|v
        ·exact FQ.f20 frk0 10 ⟨D,Q9,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,first63,n,p,plusex0,pluspolar62,q,score62,v,xrOdd,trivial⟩
        ·exact FQ.f23 frk6 15 ⟨D,E,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd,trivial⟩
     ·rcases C with C|C
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f22 frk1 20 ⟨A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk6 16 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·exact FQ.f22 frk1 21 ⟨D,Q9,V,a5,a8,b1,b8,bad62,c,d9,h3,j,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,v,x,trivial⟩
          ·exact FQ.f22 frk1 22 ⟨D,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,h,h3,j,n,plusex0,pluspolar62,q,q3,stepO0,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f22 frk1 23 ⟨C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk6 17 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (P-1*exc) (-1) with stepO0|stepO0
          ·exact FQ.f24 frk3 18 ⟨C,D,E,G,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,e2,h3,n,pluspolar62,q,score62,stepO0,v,x,xrOdd,trivial⟩
          ·rcases oddGap64 (T) (-1) with stepO1|stepO1
           ·rcases oddGap64 (i) (0) with stepO2|stepO2
            ·exact FQ.f22 frk1 24 ⟨D,E,G,U,V,a5,a8,b8,bad62,c,d9,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,x,trivial⟩
            ·exact FQ.f25 frk5 4 ⟨A,C,D,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,q,score62,stepO2,v,x,xrOdd,trivial⟩
           ·exact FQ.f23 frk6 18 ⟨C,D,E,G,Q9,U,V,a5,b3,bad62,c,d9,e2,h3,n,plusex0,pluspolar62,q,score62,stepO1,v,x,xrOdd,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f21 frk2 8 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
        ·exact FQ.f20 frk0 11 ⟨C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd,trivial⟩
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·exact FQ.f23 frk6 19 ⟨C,D,M,Q9,V,W,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
         ·exact FQ.f24 frk3 19 ⟨C,D,F,Q9,V,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h3,n,plusex0,pluspolar62,q,q3,stepO0,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 12 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 6 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases oddGap64 (s) (0) with stepO0|stepO0
        ·exact FQ.f21 frk2 9 ⟨A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,plusex0,q,score62,stepO0,x,xrOdd,trivial⟩
        ·exact FQ.f22 frk1 25 ⟨C,D,E,G,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,plusex0,pluspolar62,q,score62,stepO0,x,xrOdd,trivial⟩
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 13 ⟨C,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
        ·exact FQ.f22 frk1 26 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,x,trivial⟩
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
         ·exact FQ.f15 frk11 3 ⟨bad62,h,n,stepO0,trivial⟩
         ·exact FQ.f22 frk1 27 ⟨C,D,M,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,old62,plusex0,pluspolar62,q,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 14 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
        ·exact FQ.f22 frk1 28 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
        ·exact FQ.f25 frk5 5 ⟨A,C,D,E,G,I,M,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f21 frk2 10 ⟨A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v,trivial⟩
       ·exact FQ.f17 frk4 2 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
       ·rcases U4 with U4|U4
        ·rcases B with B|B|B
         ·exact FQ.f25 frk5 6 ⟨A,B,E,F,G,I,Q9,U,U4,V,W,a0,a8,b8,bad62,c,d9,e2,h,n,p,plusex0,score62,v,trivial⟩
         ·exact FQ.f25 frk5 7 ⟨A,B.1,B.2,E,G,I,Q9,U,U4,V,W,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,score62,v,trivial⟩
         ·exact FQ.f25 frk5 8 ⟨A,B.1,B.2,E,G,I,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,v,x,trivial⟩
        ·exact FQ.f24 frk3 20 ⟨A,E,G,I,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,score62,v,xrOdd,trivial⟩
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f23 frk6 20 ⟨A,C,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,h,n,old62,plusex0,q3,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk6 21 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·exact FQ.f21 frk2 11 ⟨C,M,U4,V,W,a8,b3,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO0,v,x,trivial⟩
           ·exact FQ.f21 frk2 12 ⟨C,M,Q9,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,v,x,xrOdd,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f23 frk6 22 ⟨A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk6 23 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·rcases oddGap64 (a) (0) with stepO1|stepO1
            ·exact FQ.f25 frk5 9 ⟨A,C,E,G,I,Q9,U,V,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,score62,stepO1,v,x,xrOdd,trivial⟩
            ·rcases oddGap64 (s) (0) with stepO2|stepO2
             ·exact FQ.f21 frk2 13 ⟨A,E,G,I,U,V,a5,bad62,c,d9,n,p,plusex0,score62,stepO0,stepO1,stepO2,v,x,trivial⟩
             ·rcases oddGap64 (l) (-1) with stepO3|stepO3
              ·exact FQ.f23 frk6 24 ⟨A,E,G,I,U,V,a5,a8,b8,bad62,c,h,h3,n,p,plusex0,score62,stepO0,stepO2,stepO3,v,x,trivial⟩
              ·rcases oddGap64 (R+zz) (-1) with stepO4|stepO4
               ·exact FQ.f23 frk6 25 ⟨A,E,G,I,U,V,a5,a8,b8,bad62,c,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2,stepO4,v,x,trivial⟩
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                ·exact FQ.f15 frk11 4 ⟨bad62,h,n,stepO5,trivial⟩
                ·rcases oddGap64 (T+g-1*uu+2*zz) (0) with stepO6|stepO6
                 ·rcases oddGap64 (T-1*uu+2*zz+2*P) (-1) with stepO7|stepO7
                  ·rcases oddGap64 (4*a-1*π₀-4*uu+8*zz+8*P) (0) with stepO8|stepO8
                   ·exact FQ.f23 frk6 26 ⟨C,E,G,U,V,a5,a8,b8,bad62,c,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2,stepO4,stepO5,stepO8,v,x,trivial⟩
                   ·rcases oddGap64 (w+zz-3*exc) (-1) with stepO9|stepO9
                    ·rcases oddGap64 (k) (1) with stepO10|stepO10
                     ·exact FQ.f23 frk6 27 ⟨C,E,G,U,V,a5,a8,b8,bad62,c,d9,h3,p,score62,stepO0,stepO10,stepO2,stepO3,stepO4,stepO5,stepO7,stepO9,v,trivial⟩
                     ·exact FQ.f24 frk3 21 ⟨A,C,E,G,I,U,V,a5,a8,b3,b8,bad62,c,d9,h3,n,p,pluspolar62,score62,stepO10,stepO6,stepO8,stepO9,v,trivial⟩
                    ·exact FQ.f21 frk2 14 ⟨C,V,a5,a8,b3,b8,bad62,c,d9,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO5,stepO6,stepO8,stepO9,x,trivial⟩
                  ·exact FQ.f22 frk1 29 ⟨C,U,V,a5,a8,b8,bad62,c,d9,n,plusex0,score62,stepO0,stepO1,stepO2,stepO4,stepO5,stepO6,stepO7,v,trivial⟩
                 ·exact FQ.f23 frk6 28 ⟨A,C,I,U,V,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO5,stepO6,v,x,trivial⟩
           ·exact FQ.f25 frk5 10 ⟨A,C,E,G,I,Q9,U,a5,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,stepO0,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f21 frk2 15 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
         ·exact FQ.f20 frk0 15 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO0|stepO0
          ·exact FQ.f23 frk6 29 ⟨C,V,W,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
          ·rcases oddGap64 (z+3*i+2*m-1*π₀) (0) with stepO1|stepO1
           ·rcases oddGap64 (s) (0) with stepO2|stepO2
            ·exact FQ.f20 frk0 16 ⟨U4,V,W,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,h,p,plusex0,q,q3,score62,stepO2,x,trivial⟩
            ·rcases oddGap64 (i) (0) with stepO3|stepO3
             ·exact FQ.f23 frk6 30 ⟨C,U4,V,W,a7,a8,b3,b8,bad62,c,c3,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO2,stepO3,x,trivial⟩
             ·exact FQ.f24 frk3 22 ⟨C,F,V,W,Xh,a7,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62,q,q3,stepO3,x,trivial⟩
           ·exact FQ.f23 frk6 31 ⟨C,V,W,Xh,a5,a7,b3,b8,bad62,c,c3,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,q3,score62,stepO1,x,trivial⟩
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f24 frk3 23 ⟨A,C,D,I,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,n,old62,p,plusex0,pluspolar62,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f26 frk13 0 ⟨A,C,D,I,L,Q9,U4,V,Xh,a1,a5,a8,b1,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk14 0 ⟨C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62,q3,v,x,xrOdd,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f24 frk3 24 ⟨A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk2 16 ⟨A,D,I,L,M,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,old62,plusex0,q3,x,xrOdd,trivial⟩
          ·exact FQ.f24 frk3 25 ⟨A,C,E,G,I,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f22 frk1 30 ⟨C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,e2,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
         ·exact FQ.f18 frk10 1 ⟨D,L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd,trivial⟩
         ·exact FQ.f22 frk1 31 ⟨C,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 17 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 7 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases oddGap64 (a) (1) with stepO0|stepO0
        ·rcases oddGap64 (rB-1*exc) (1) with stepO1|stepO1
         ·rcases oddGap64 (s) (0) with stepO2|stepO2
          ·exact FQ.f21 frk2 17 ⟨A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,plusex0,q,score62,stepO2,x,xrOdd,trivial⟩
          ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO3|stepO3
           ·exact FQ.f15 frk11 5 ⟨bad62,h,n,stepO3,trivial⟩
           ·exact FQ.f23 frk14 1 ⟨A,C,E,G,I,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,plusex0,stepO2,stepO3,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk14 2 ⟨A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,q,score62,stepO1,x,trivial⟩
        ·exact FQ.f23 frk14 3 ⟨A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,plusex0,q,score62,stepO0,x,xrOdd,trivial⟩
  ·rcases c0 with c0|c0
   ·rcases C with C|C
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 18 ⟨C,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,trivial⟩
       ·exact FQ.f22 frk15 0 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,x,trivial⟩
       ·exact FQ.f22 frk15 1 ⟨C,Q9,U4,V,W,a8,b3,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 19 ⟨C,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
       ·exact FQ.f20 frk0 20 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
       ·rcases oddGap64 (b) (0) with stepO0|stepO0
        ·rcases oddGap64 (z) (0) with stepO1|stepO1
         ·exact FQ.f22 frk15 2 ⟨A,C,I,M,Q9,U4,V,a5,a8,b3,b8,bad62,c,c1,h,n,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO1,x,xrOdd,trivial⟩
         ·rcases oddGap64 (g₁) (0) with stepO2|stepO2
          ·rcases oddGap64 (i) (0) with stepO3|stepO3
           ·rcases oddGap64 (l) (-3) with stepO4|stepO4
            ·exact FQ.f22 frk15 3 ⟨A,C,I,M,Q9,V,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO4,x,xrOdd,trivial⟩
            ·exact FQ.f22 frk15 4 ⟨A,C,I,M,U4,V,W,a8,b3,b8,bad62,c,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO2,stepO3,stepO4,x,trivial⟩
           ·exact FQ.f21 frk2 18 ⟨A,C,I,M,Q9,a5,a8,b3,b8,bad62,c,c1,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q,stepO3,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk2 19 ⟨C,M,Q9,V,a8,b3,b8,bad62,c,c1,d9,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO2,x,xrOdd,trivial⟩
        ·exact FQ.f21 frk2 20 ⟨C,M,Q9,a5,a8,b3,b8,bad62,c,c1,d9,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO0,x,xrOdd,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f21 frk2 21 ⟨C,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·exact FQ.f18 frk10 2 ⟨L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·exact FQ.f21 frk2 22 ⟨C,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 21 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
       ·exact FQ.f22 frk15 5 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
       ·exact FQ.f24 frk3 26 ⟨A,C,E,G,I,Q9,U4,V,W,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 22 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 8 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (3) with stepO0|stepO0
        ·exact FQ.f23 frk14 4 ⟨A,C,E,G,I,M,Q9,U4,V,a5,a8,b8,bad62,c,first63,h,n,plusex0,q,score62,stepO0,x,xrOdd,trivial⟩
        ·rcases oddGap64 (3*i+2*m-1*π₀) (-1) with stepO1|stepO1
         ·rcases oddGap64 (m-4*g₁-2*rB) (-3) with stepO2|stepO2
          ·exact FQ.f23 frk14 5 ⟨A,C,E,G,I,M,Q9,V,a8,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO2,x,xrOdd,trivial⟩
          ·rcases oddGap64 (T-1*P-2*exc) (-1) with stepO3|stepO3
           ·rcases oddGap64 (i) (0) with stepO4|stepO4
            ·exact FQ.f23 frk14 6 ⟨A,C,E,G,I,M,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,n,p,score62,stepO3,stepO4,x,trivial⟩
            ·exact FQ.f24 frk3 27 ⟨A,C,E,G,I,Q9,V,a8,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO4,x,xrOdd,trivial⟩
           ·exact FQ.f22 frk15 6 ⟨A,C,E,G,I,M,U4,V,W,a5,bad62,c,e2,first63,h,h3,n,plusex0,q,score62,stepO3,x,trivial⟩
         ·exact FQ.f23 frk14 7 ⟨A,C,E,G,I,M,Q9,V,a5,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,score62,stepO1,x,xrOdd,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f20 frk0 23 ⟨A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd,trivial⟩
      ·exact FQ.f18 frk10 3 ⟨L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·exact FQ.f23 frk14 8 ⟨A,C,E,G,I,L,U4,V,a0,a5,a8,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases c with c|c|c
      ·exact FQ.f16 frk7 9 ⟨D,L,Q9,V,W,Xh,a0,bad62,c,d9,e2,first63,h,plusex0,pluspolar62.1,pluspolar62.2,q,trivial⟩
      ·exact FQ.f17 frk4 3 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
      ·rcases C with C|C
       ·exact FQ.f23 frk14 9 ⟨C,F,M,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
       ·exact FQ.f24 frk3 28 ⟨C,D,E,F,G,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c1,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f16 frk7 10 ⟨D,L,Q9,V,Xh,bad62,c,d9,e2,first63,h,plusex0,pluspolar62.1,pluspolar62.2,q,x,xrOdd,trivial⟩
      ·exact FQ.f16 frk7 11 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
      ·exact FQ.f20 frk0 24 ⟨D,F,Q9,V,Xh,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,plusex0,pluspolar62.1,pluspolar62.2,q,x,xrOdd,trivial⟩
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 25 ⟨C,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,trivial⟩
        ·exact FQ.f22 frk15 7 ⟨C,Q9,V,W,Xh,a0,a1,a8,b3,b8,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,x,trivial⟩
        ·exact FQ.f23 frk14 10 ⟨C,F,M,Q9,U4,V,W,a5,a8,b3,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 26 ⟨C,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
        ·exact FQ.f20 frk0 27 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (s) (0) with stepO1|stepO1
          ·exact FQ.f20 frk0 28 ⟨C,M,Q9,V,a8,b3,b8,bad62,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO1,x,xrOdd,trivial⟩
          ·rcases oddGap64 (m) (0) with stepO2|stepO2
           ·exact FQ.f21 frk2 23 ⟨C,M,Q9,V,a5,a8,b3,b8,bad62,c,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO0,stepO1,stepO2,x,xrOdd,trivial⟩
           ·exact FQ.f21 frk2 24 ⟨C,U4,V,W,a5,a8,b3,b8,bad62,c,first63,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,stepO2,x,trivial⟩
         ·exact FQ.f21 frk2 25 ⟨C,M,Q9,V,a5,a8,b3,b8,bad62,c,d9,e2,first63,h3,p,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO0,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f21 frk2 26 ⟨C,L,U4,V,a0,a5,a8,b3,b8,bad62,c,d9,first63,n,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
       ·exact FQ.f18 frk10 4 ⟨D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd,trivial⟩
       ·exact FQ.f21 frk2 27 ⟨C,D,L,M,U4,a0,a5,a8,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,q,x,xrOdd,trivial⟩
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 29 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
        ·exact FQ.f22 frk15 8 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
        ·exact FQ.f25 frk5 11 ⟨A,C,D,E,G,I,M,Q9,U4,V,W,a5,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk0 30 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
        ·exact FQ.f16 frk7 12 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
        ·rcases oddGap64 (k-2*exc) (0) with stepO0|stepO0
         ·rcases oddGap64 (m-2*exc) (0) with stepO1|stepO1
          ·rcases oddGap64 (s) (0) with stepO2|stepO2
           ·exact FQ.f21 frk2 28 ⟨A,C,E,G,I,M,Q9,V,a5,bad62,c,d9,first63,h3,n,p,plusex0,score62,stepO2,x,xrOdd,trivial⟩
           ·exact FQ.f23 frk14 11 ⟨A,C,E,G,I,M,Q9,V,a5,a8,b8,bad62,c,first63,h,h3,n,p,score62,stepO1,stepO2,x,xrOdd,trivial⟩
          ·exact FQ.f22 frk15 9 ⟨A,C,E,G,I,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,stepO0,stepO1,x,trivial⟩
         ·exact FQ.f23 frk14 12 ⟨A,C,E,G,I,M,U4,V,W,a5,a8,b8,bad62,c,first63,h,h3,n,p,plusex0,score62,stepO0,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk0 31 ⟨A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f18 frk10 5 ⟨D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd,trivial⟩
       ·exact FQ.f23 frk14 13 ⟨A,C,D,E,G,I,L,M,U4,a0,a5,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,x,xrOdd,trivial⟩
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases c0 with c0|c0
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f21 frk2 29 ⟨C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
         ·exact FQ.f22 frk15 10 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
         ·exact FQ.f22 frk15 11 ⟨C,F,Q9,U4,W,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,n,old62,plusex0,pluspolar62,v,x,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f24 frk3 29 ⟨C,D,E,F,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v,trivial⟩
         ·exact FQ.f22 frk15 12 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
         ·rcases oddGap64 (P) (0) with stepO0|stepO0
          ·exact FQ.f25 frk5 12 ⟨C,E,F,G,Q9,U,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
          ·exact FQ.f24 frk3 30 ⟨C,D,E,F,G,U,V,Xh,a5,a8,b3,b8,bad62,c,d9,e2,h,n,plusex0,pluspolar62,score62,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f19 frk8 2 ⟨C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f21 frk2 30 ⟨C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f24 frk3 31 ⟨C,D,E,F,G,M,Q9,U4,V,W,a0,a5,a8,b8,bad62,c,c0,c3,e2,first63,h,n,old62,plusex0,pluspolar62,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f15 frk11 6 ⟨L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd,trivial⟩
       ·exact FQ.f18 frk10 6 ⟨L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,xrOdd,trivial⟩
       ·rcases v with v|v
        ·exact FQ.f22 frk15 13 ⟨D,F,U4,V,Xh,a0,a5,a8,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62,q,score62,v,xrOdd,trivial⟩
        ·exact FQ.f24 frk16 0 ⟨D,E,F,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd,trivial⟩
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f22 frk15 14 ⟨A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk14 14 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (m) (0) with stepO0|stepO0
           ·exact FQ.f23 frk14 15 ⟨D,F,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,h3,j,n,plusex0,pluspolar62,q,q3,score62,stepO0,v,x,xrOdd,trivial⟩
           ·exact FQ.f23 frk14 16 ⟨D,F,Q9,V,Xh,a5,a8,b1,b8,bad62,c,d9,e7,h3,j,n,plusex0,pluspolar62,q,q3,score62,stepO0,v,xrOdd,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f22 frk15 15 ⟨C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk14 17 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (i) (0) with stepO0|stepO0
           ·exact FQ.f23 frk14 18 ⟨D,E,F,G,U,V,a5,a8,b8,bad62,c,d9,e2,n,plusex0,pluspolar62,q,score62,stepO0,v,x,trivial⟩
           ·exact FQ.f20 frk17 0 ⟨D,F,Q9,a5,a8,b8,bad62,c,c3,d9,e7,h3,old62,plusex0,pluspolar62,q,stepO0,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f21 frk2 31 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
         ·exact FQ.f20 frk17 1 ⟨C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (m) (0) with stepO0|stepO0
          ·exact FQ.f24 frk16 1 ⟨C,D,F,Q9,V,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,x,xrOdd,trivial⟩
          ·exact FQ.f24 frk16 2 ⟨C,D,F,Q9,U4,V,a7,a8,b3,b8,bad62,c,c3,d9,e7,first63,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,xrOdd,trivial⟩
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f19 frk8 3 ⟨D,L,Q9,U4,V,Xh,a5,b1,bad62,c,d9,n,old62,p,plusex0,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk18 0 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk18 1 ⟨D,F,L,Q9,U4,V,Xh,a5,a8,b8,bad62,c,c0,d9,n,plusex0,pluspolar62,q,score62,v,x,xrOdd,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f24 frk16 3 ⟨C,D,E,F,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,e2,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk18 2 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd,trivial⟩
          ·exact FQ.f24 frk16 4 ⟨D,E,F,G,L,Q9,U,U4,V,Xh,a5,a8,b8,bad62,c,d9,n,plusex0,pluspolar62,q,score62,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f23 frk14 19 ⟨C,D,F,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
         ·exact FQ.f18 frk10 7 ⟨L,Q9,U4,V,Xh,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,pluspolar62,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk14 20 ⟨C,D,F,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk17 2 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 13 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f23 frk14 21 ⟨C,D,E,F,G,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,x,xrOdd,trivial⟩
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·exact FQ.f21 frk18 3 ⟨C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
        ·exact FQ.f22 frk15 16 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·exact FQ.f21 frk18 4 ⟨F,Q9,V,W,a0,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,score62,stepO0,v,trivial⟩
         ·exact FQ.f22 frk15 17 ⟨C,F,Q9,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk17 3 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
        ·exact FQ.f22 frk15 18 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
        ·exact FQ.f24 frk16 5 ⟨C,D,E,F,G,Q9,V,W,a0,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,p,plusex0,pluspolar62,v,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f21 frk18 5 ⟨A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v,trivial⟩
       ·exact FQ.f17 frk4 4 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO0|stepO0
        ·rcases oddGap64 (H) (0) with stepO1|stepO1
         ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO2|stepO2
          ·exact FQ.f25 frk5 13 ⟨D,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO2,v,trivial⟩
          ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO3|stepO3
           ·exact FQ.f26 frk13 1 ⟨D,E,G,Q9,U,V,W,Xh,a8,b1,b8,bad62,c,c3,h,n,old62,p,plusex0,q,stepO1,stepO3,v,trivial⟩
           ·rcases oddGap64 (b) (0) with stepO4|stepO4
            ·rcases oddGap64 (g₁) (0) with stepO5|stepO5
             ·rcases oddGap64 (yy) (0) with stepO6|stepO6
              ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO7|stepO7
               ·exact FQ.f25 frk5 14 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO7,v,trivial⟩
               ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO8|stepO8
                ·rcases oddGap64 (rC) (0) with stepO9|stepO9
                 ·exact FQ.f25 frk5 15 ⟨D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO9,v,trivial⟩
                 ·rcases oddGap64 (i) (0) with stepO10|stepO10
                  ·exact FQ.f25 frk5 16 ⟨D,E,F,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,d9,h,n,old62,p,plusex0,score62,stepO1,stepO10,v,trivial⟩
                  ·rcases oddGap64 (exc) (0) with stepO11|stepO11
                   ·rcases oddGap64 (H) (-1) with stepO12|stepO12
                    ·exact FQ.f25 frk5 17 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,d9,h,n,old62,p,plusaug20,plusex0,q,stepO12,v,trivial⟩
                    ·rcases oddGap64 (a-1*z) (0) with stepO13|stepO13
                     ·rcases oddGap64 (d-1*P) (-1) with stepO14|stepO14
                      ·exact FQ.f25 frk5 18 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,stepO1,stepO14,v,trivial⟩
                      ·rcases oddGap64 (s+T+g₁) (-1) with stepO15|stepO15
                       ·exact FQ.f25 frk5 19 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO15,v,trivial⟩
                       ·rcases oddGap64 (w+yr-1*zz) (-1) with stepO16|stepO16
                        ·rcases oddGap64 (k+2*i-1*m) (0) with stepO17|stepO17
                         ·rcases oddGap64 (4*T+π₀) (-1) with stepO18|stepO18
                          ·rcases oddGap64 (4*i-1*e+4*m-1*π₀) (0) with stepO19|stepO19
                           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO20|stepO20
                            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO21|stepO21
                             ·exact FQ.f15 frk11 7 ⟨bad62,h,n,stepO21,trivial⟩
                             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO22|stepO22
                              ·exact FQ.f15 frk11 8 ⟨bad62,h,stepO20,stepO22,trivial⟩
                              ·exact FQ.f15 frk11 9 ⟨stepO17,stepO21,stepO22,stepO7,trivial⟩
                            ·rcases oddGap64 (P) (1) with stepO21|stepO21
                             ·rcases oddGap64 (s) (3) with stepO22|stepO22
                              ·exact FQ.f25 frk5 20 ⟨D,E,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO20,stepO22,v,trivial⟩
                              ·rcases oddGap64 (k-8*P) (-7) with stepO23|stepO23
                               ·exact FQ.f16 frk7 14 ⟨D,Q9,W,a7,a8,b8,c,h,plusaug20,q,stepO21,stepO22,stepO23,stepO3,trivial⟩
                               ·rcases oddGap64 (R+yr-1*zz) (-6) with stepO24|stepO24
                                ·rcases oddGap64 (s) (4) with stepO25|stepO25
                                 ·exact FQ.f23 frk14 22 ⟨D,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO23,stepO24,stepO25,v,trivial⟩
                                 ·exact FQ.f20 frk17 4 ⟨D,Q9,W,a0,a7,a8,b8,c,p,plusaug20,q,stepO11,stepO12,stepO21,stepO25,stepO3,stepO7,stepO8,trivial⟩
                                ·exact FQ.f24 frk16 6 ⟨D,E,G,Q9,U,W,a0,a7,a8,b8,c,h,p,plusaug20,plusex0,q,stepO20,stepO22,stepO24,stepO3,v,trivial⟩
                             ·exact FQ.f25 frk5 21 ⟨D,E,F,G,U,V,Xh,a5,a7,a8,b8,c,h,h3,p,plusaug20,plusex0,stepO12,stepO14,stepO20,stepO21,stepO3,stepO8,v,trivial⟩
                           ·exact FQ.f25 frk5 22 ⟨D,E,G,Q9,U,V,W,Xh,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO19,v,trivial⟩
                          ·exact FQ.f25 frk5 23 ⟨D,E,G,Q9,U,V,W,Xh,a8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO18,v,trivial⟩
                         ·exact FQ.f25 frk5 24 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,n,old62,p,plusex0,q,stepO1,stepO17,v,trivial⟩
                        ·exact FQ.f24 frk16 7 ⟨D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO16,trivial⟩
                     ·exact FQ.f26 frk13 2 ⟨D,E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO1,stepO13,stepO3,v,trivial⟩
                   ·exact FQ.f25 frk5 25 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,q,stepO1,stepO11,v,trivial⟩
                ·exact FQ.f25 frk5 26 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,p,plusex0,q,stepO1,stepO8,v,trivial⟩
              ·exact FQ.f25 frk5 27 ⟨D,E,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO6,v,trivial⟩
             ·exact FQ.f25 frk5 28 ⟨D,E,F,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,stepO5,v,trivial⟩
            ·exact FQ.f25 frk5 29 ⟨D,E,G,Q9,U,W,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,q,score62,stepO4,v,trivial⟩
         ·exact FQ.f26 frk13 3 ⟨A,D,E,G,I,Q9,U,V,W,a0,a5,a8,b8,bad62,c,c3,d9,e2,h,n,p,plusex0,score62,stepO1,v,trivial⟩
        ·exact FQ.f25 frk5 30 ⟨E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,score62,stepO0,v,trivial⟩
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f24 frk16 8 ⟨A,C,F,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,first63,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk14 23 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases B with B|B|B
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO1|stepO1
             ·exact FQ.f22 frk15 19 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO1,v,x,trivial⟩
             ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO2|stepO2
              ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO3|stepO3
               ·exact FQ.f15 frk11 10 ⟨bad62,h,stepO0,stepO3,trivial⟩
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO4|stepO4
                ·exact FQ.f15 frk11 11 ⟨bad62,h,n,stepO4,trivial⟩
                ·rcases oddGap64 (w+uu+rB) (0) with stepO5|stepO5
                 ·rcases oddGap64 (d) (-1) with stepO6|stepO6
                  ·exact FQ.f21 frk18 6 ⟨A,C,F,I,U4,W,a8,b3,b8,c,c0,d9,h,h3,plusex0,pluspolar62,stepO4,stepO6,v,x,trivial⟩
                  ·rcases oddGap64 (z) (0) with stepO7|stepO7
                   ·exact FQ.f23 frk14 24 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,j,plusex0,pluspolar62,q,q3,stepO4,stepO7,v,x,trivial⟩
                   ·rcases oddGap64 (exc) (0) with stepO8|stepO8
                    ·rcases oddGap64 (d) (0) with stepO9|stepO9
                     ·rcases oddGap64 (P) (0) with stepO10|stepO10
                      ·rcases oddGap64 (yr-1*uu) (0) with stepO11|stepO11
                       ·rcases oddGap64 (k-1*m) (0) with stepO12|stepO12
                        ·rcases oddGap64 (4*T+π₀) (-1) with stepO13|stepO13
                         ·rcases oddGap64 (4*m-1*π₀) (0) with stepO14|stepO14
                          ·rcases oddGap64 (R-1*g₁) (0) with stepO15|stepO15
                           ·rcases oddGap64 (H) (0) with stepO16|stepO16
                            ·rcases oddGap64 (xr) (-2) with stepO17|stepO17
                             ·exact FQ.f23 frk14 25 ⟨A,B,C,F,I,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,stepO15,stepO17,stepO4,v,x,trivial⟩
                             ·rcases oddGap64 (R-1*g₁-1*rB) (-2) with stepO18|stepO18
                              ·exact FQ.f23 frk14 26 ⟨A,B,C,F,I,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q3,stepO10,stepO18,stepO4,stepO6,v,trivial⟩
                              ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO19|stepO19
                               ·rcases oddGap64 (a) (1) with stepO20|stepO20
                                ·exact FQ.f20 frk17 5 ⟨B,C,F,U4,W,a8,b3,b8,c,h,plusex0,stepO18,stepO19,stepO20,stepO4,v,x,trivial⟩
                                ·exact FQ.f21 frk18 7 ⟨B,F,a7,c0,stepO1,stepO10,stepO11,stepO12,stepO13,stepO14,stepO16,stepO17,stepO18,stepO2,stepO20,stepO5,stepO7,stepO8,stepO9,xrOdd,trivial⟩
                               ·exact FQ.f21 frk18 8 ⟨B,F,a7,d9,stepO1,stepO10,stepO11,stepO12,stepO13,stepO14,stepO16,stepO17,stepO18,stepO19,stepO2,stepO5,stepO7,stepO8,stepO9,xrOdd,trivial⟩
                            ·exact FQ.f23 frk14 27 ⟨A,B,C,F,I,a8,b1,b3,b8,c,c0,h,h3,plusex0,pluspolar62,q3,stepO10,stepO15,stepO16,stepO4,stepO6,v,xrOdd,trivial⟩
                           ·rcases oddGap64 (l-2*g₁) (3) with stepO16|stepO16
                            ·rcases oddGap64 (s-3*g₁) (4) with stepO17|stepO17
                             ·exact FQ.f21 frk18 9 ⟨A,B,C,F,I,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO15,stepO17,stepO4,v,x,trivial⟩
                             ·rcases oddGap64 (a) (3) with stepO18|stepO18
                              ·exact FQ.f10 frk19 0 ⟨B,F,U4,W,a8,b8,c,h,stepO17,stepO18,trivial⟩
                              ·exact FQ.f20 frk17 6 ⟨A,F,I,L,W,a8,b8,c,c0,h3,plusex0,q,stepO16,stepO18,stepO3,stepO4,v,x,trivial⟩
                            ·exact FQ.f22 frk15 20 ⟨A,B,C,F,I,U4,W,a8,b3,b8,c,c0,h,h3,n,plusex0,pluspolar62,q,stepO16,stepO4,v,x,trivial⟩
                          ·exact FQ.f22 frk15 21 ⟨A,C,I,L,U4,W,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO14,stepO4,v,x,trivial⟩
                         ·exact FQ.f23 frk14 28 ⟨A,B,C,F,I,U4,W,a8,b1,b3,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO13,stepO4,v,x,trivial⟩
                        ·exact FQ.f15 frk11 12 ⟨L,bad62,n,stepO0,stepO12,trivial⟩
                       ·exact FQ.f23 frk14 29 ⟨A,B,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO11,stepO4,v,x,trivial⟩
                      ·exact FQ.f21 frk18 10 ⟨A,C,F,I,U4,W,a8,b3,b8,c,c0,d9,h,h3,plusex0,pluspolar62,stepO10,stepO4,v,trivial⟩
                     ·exact FQ.f23 frk14 30 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO4,stepO9,v,trivial⟩
                    ·exact FQ.f23 frk14 31 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,pluspolar62,q,q3,stepO4,stepO8,v,x,trivial⟩
                 ·exact FQ.f23 frk20 0 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO4,stepO5,x,trivial⟩
              ·exact FQ.f24 frk16 9 ⟨A,B,C,F,I,U4,W,a8,b1,b8,bad62,c,c0,h,h3,j,n,plusex0,pluspolar62,q,q3,stepO2,v,x,trivial⟩
            ·exact FQ.f23 frk20 1 ⟨A,B,C,F,I,U4,W,a8,b1,b3,b8,c,c0,h,h3,j,plusex0,pluspolar62,q,q3,stepO0,v,x,trivial⟩
           ·rcases oddGap64 (H) (0) with stepO0|stepO0
            ·rcases oddGap64 (o) (0) with stepO1|stepO1
             ·rcases oddGap64 (P+rB-2*exc) (0) with stepO2|stepO2
              ·exact FQ.f19 frk8 4 ⟨B.1,B.2,D,U4,a8,b8,bad62,c,c3,d9,h,h3,old62,stepO0,stepO1,stepO2,x,trivial⟩
              ·rcases oddGap64 (z) (0) with stepO3|stepO3
               ·exact FQ.f19 frk8 5 ⟨B.1,B.2,D,Q9,U4,W,a8,b8,bad62,c,c3,h,old62,plusex0,q,stepO0,stepO3,x,trivial⟩
               ·rcases oddGap64 (i) (0) with stepO4|stepO4
                ·exact FQ.f19 frk8 6 ⟨B.1,B.2,F,U4,W,a8,b8,bad62,c,h,h3,old62,plusex0,stepO0,stepO4,x,trivial⟩
                ·rcases oddGap64 (exc) (0) with stepO5|stepO5
                 ·rcases oddGap64 (H) (-1) with stepO6|stepO6
                  ·exact FQ.f19 frk8 7 ⟨B.1,B.2,D,U4,W,a8,b8,bad62,c,d9,h,h3,old62,plusaug20,plusex0,q,stepO6,x,trivial⟩
                  ·rcases oddGap64 (o) (-1) with stepO7|stepO7
                   ·exact FQ.f5 frk21 0 ⟨A,I,d9,plusaug20,stepO3,stepO7,trivial⟩
                   ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO8|stepO8
                    ·rcases oddGap64 (P) (0) with stepO9|stepO9
                     ·rcases oddGap64 (s+T+g₁) (-1) with stepO10|stepO10
                      ·exact FQ.f19 frk8 8 ⟨B.1,B.2,D,U4,W,a8,b8,bad62,c3,d9,h,h3,old62,plusex0,stepO0,stepO1,stepO10,x,trivial⟩
                      ·rcases oddGap64 (k+2*i-1*m) (0) with stepO11|stepO11
                       ·rcases oddGap64 (k-2*a-4*g₁-2*rB) (-5) with stepO12|stepO12
                        ·exact FQ.f19 frk8 9 ⟨B.1,B.2,D,Q9,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,stepO0,stepO1,stepO12,x,trivial⟩
                        ·rcases oddGap64 (3*l+8*s-2*a-2*d-1*o+2*z-12*i+2*R-2*w-8*m-4*P-2*exc) (1) with stepO13|stepO13
                         ·rcases oddGap64 (T) (-4) with stepO14|stepO14
                          ·rcases oddGap64 (s+2*y-2*g₁+6*P-1*exc) (6) with stepO15|stepO15
                           ·rcases oddGap64 (a) (1) with stepO16|stepO16
                            ·exact FQ.f11 frk22 0 ⟨B.1,B.2,D,U4,W,a8,b8,h,p,plusaug20,stepO1,stepO14,stepO16,trivial⟩
                            ·exact FQ.f16 frk7 15 ⟨A,B.1,B.2,bad62,h3,old62,q,stepO0,stepO1,stepO12,stepO15,stepO16,xrOdd,trivial⟩
                           ·exact FQ.f15 frk11 13 ⟨A,B.1,B.2,D,I,U4,W,a8,b8,c,h,p,plusaug20,plusex0,stepO1,stepO15,stepO9,trivial⟩
                          ·rcases oddGap64 (T) (-3) with stepO15|stepO15
                           ·rcases oddGap64 (a) (1) with stepO16|stepO16
                            ·exact FQ.f17 frk4 5 ⟨B.1,B.2,U4,W,h,p,plusaug20,stepO1,stepO10,stepO13,stepO15,stepO16,stepO3,stepO5,stepO6,stepO8,stepO9,trivial⟩
                            ·exact FQ.f16 frk7 16 ⟨B.1,B.2,a5,bad62,c,h3,old62,plusex0,stepO0,stepO12,stepO14,stepO16,stepO4,x,xrOdd,trivial⟩
                           ·exact FQ.f16 frk7 17 ⟨B.1,B.2,Q9,a5,bad62,c,d9,h3,old62,plusex0,stepO0,stepO15,stepO4,x,xrOdd,trivial⟩
                         ·exact FQ.f19 frk8 10 ⟨B.1,B.2,D,U4,W,a8,b8,c,c3,d9,h3,old62,plusex0,stepO0,stepO1,stepO11,stepO13,x,trivial⟩
                       ·exact FQ.f19 frk8 11 ⟨B.1,B.2,D,U4,W,a8,b8,bad62,c,c3,d9,h3,old62,plusex0,stepO0,stepO1,stepO11,x,trivial⟩
                     ·exact FQ.f19 frk8 12 ⟨B.1,B.2,D,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,stepO0,stepO7,stepO9,trivial⟩
                    ·exact FQ.f19 frk8 13 ⟨B.1,B.2,D,U4,W,a8,b8,bad62,c,c3,d9,h,h3,plusex0,q,stepO0,stepO8,x,trivial⟩
                 ·exact FQ.f20 frk17 7 ⟨A,B.1,B.2,D,I,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,stepO0,stepO2,stepO5,trivial⟩
             ·exact FQ.f19 frk8 14 ⟨B.1,B.2,D,Q9,U4,W,a8,b8,bad62,c,c3,h,h3,old62,plusex0,q,stepO0,stepO1,trivial⟩
            ·exact FQ.f24 frk16 10 ⟨A,B.1,B.2,C,F,I,M,U4,V,W,a8,b3,b8,bad62,c,c3,h,h3,n,p,plusex0,q,score62,stepO0,v,x,trivial⟩
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO1|stepO1
             ·rcases oddGap64 (3*k-11*m+2*π₀) (-1) with stepO2|stepO2
              ·exact FQ.f18 frk10 8 ⟨B.1,B.2,C,L,U4,W,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO2,v,x,trivial⟩
              ·rcases oddGap64 (w+uu+rB) (0) with stepO3|stepO3
               ·rcases oddGap64 (d-1*R+T+g-1*uu+2*g₁) (0) with stepO4|stepO4
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                 ·exact FQ.f15 frk11 14 ⟨bad62,h,n,stepO5,trivial⟩
                 ·rcases oddGap64 (i) (0) with stepO6|stepO6
                  ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO7|stepO7
                   ·exact FQ.f19 frk8 15 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO7,v,x,trivial⟩
                   ·rcases oddGap64 (z) (0) with stepO8|stepO8
                    ·exact FQ.f19 frk8 16 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c0,h,plusex0,pluspolar62,stepO1,stepO8,v,x,trivial⟩
                    ·rcases oddGap64 (d-1*R+T+g-1*uu+2*g₁) (-1) with stepO9|stepO9
                     ·exact FQ.f19 frk8 17 ⟨B.1,B.2,C,F,L,U4,W,a8,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO9,v,x,trivial⟩
                     ·rcases oddGap64 (exc) (0) with stepO10|stepO10
                      ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO11|stepO11
                       ·exact FQ.f15 frk11 15 ⟨bad62,h,stepO0,stepO11,trivial⟩
                       ·rcases oddGap64 (e) (0) with stepO12|stepO12
                        ·rcases oddGap64 (d+P) (0) with stepO13|stepO13
                         ·rcases oddGap64 (yr-1*uu) (0) with stepO14|stepO14
                          ·rcases oddGap64 (k+2*i-1*m) (0) with stepO15|stepO15
                           ·rcases oddGap64 (4*T+π₀) (-1) with stepO16|stepO16
                            ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO17|stepO17
                             ·rcases oddGap64 (w) (-1) with stepO18|stepO18
                              ·rcases oddGap64 (s-3*g₁) (0) with stepO19|stepO19
                               ·rcases oddGap64 (R-1*g₁) (-1) with stepO20|stepO20
                                ·rcases oddGap64 (w) (-2) with stepO21|stepO21
                                 ·exact FQ.f18 frk10 9 ⟨B.1,B.2,C,F,L,W,a8,b3,b8,c0,d9,h3,plusex0,pluspolar62,stepO1,stepO21,v,x,trivial⟩
                                 ·exact FQ.f19 frk8 18 ⟨F,a8,b8,e7,pluspolar62,stepO19,stepO20,stepO21,stepO3,stepO4,stepO5,stepO6,stepO7,xrOdd,trivial⟩
                                ·exact FQ.f19 frk8 19 ⟨B.1,B.2,C,F,L,W,a8,b3,b8,d9,plusex0,stepO1,stepO18,stepO19,stepO20,stepO5,stepO8,v,x,trivial⟩
                               ·exact FQ.f19 frk8 20 ⟨B.1,B.2,C,F,L,W,a8,b3,b8,c0,h3,plusex0,pluspolar62,stepO0,stepO1,stepO18,stepO19,v,x,trivial⟩
                              ·rcases oddGap64 (R-1*g₁) (-1) with stepO19|stepO19
                               ·exact FQ.f17 frk4 6 ⟨B.1,B.2,C,F,L,a8,b3,b8,c0,h3,plusex0,pluspolar62,stepO1,stepO18,stepO19,x,trivial⟩
                               ·rcases oddGap64 (m-4*g₁) (2) with stepO20|stepO20
                                ·rcases oddGap64 (l+2*yr-2*g₁+3*P) (-2) with stepO21|stepO21
                                 ·exact FQ.f20 frk17 8 ⟨C,D,F,U4,W,a8,b8,e7,h,h3,plusex0,q,stepO1,stepO11,stepO17,stepO21,stepO4,stepO6,v,x,trivial⟩
                                 ·rcases oddGap64 (4*s+6*uu-12*g₁+P+rB-1*exc) (2) with stepO22|stepO22
                                  ·exact FQ.f21 frk18 11 ⟨F,U4,W,a8,b8,e7,h,n,stepO10,stepO13,stepO14,stepO17,stepO18,stepO21,stepO22,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8,trivial⟩
                                  ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO23|stepO23
                                   ·exact FQ.f20 frk17 9 ⟨B.1,B.2,D,stepO0,stepO10,stepO12,stepO13,stepO14,stepO15,stepO16,stepO17,stepO19,stepO2,stepO20,stepO22,stepO23,stepO3,stepO7,stepO8,stepO9,xrOdd,trivial⟩
                                   ·exact FQ.f20 frk17 10 ⟨B.1,B.2,C,D,F,L,W,a8,b3,b8,c0,h3,n,plusex0,stepO0,stepO1,stepO21,stepO22,stepO23,v,x,trivial⟩
                                ·exact FQ.f18 frk10 10 ⟨C,D,L,W,a8,b3,b8,h3,plusex0,q,stepO1,stepO12,stepO13,stepO19,stepO20,stepO4,v,trivial⟩
                             ·exact FQ.f19 frk8 21 ⟨B.1,B.2,C,F,L,U4,W,a8,b8,h,h3,plusex0,pluspolar62,stepO1,stepO17,stepO4,v,x,trivial⟩
                            ·exact FQ.f19 frk8 22 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,c0,h,h3,plusex0,pluspolar62,stepO1,stepO16,v,x,trivial⟩
                           ·exact FQ.f15 frk11 16 ⟨bad62,n,stepO0,stepO15,trivial⟩
                          ·exact FQ.f19 frk8 23 ⟨B.1,B.2,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO14,v,x,trivial⟩
                         ·exact FQ.f19 frk8 24 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO13,v,trivial⟩
                        ·exact FQ.f17 frk4 7 ⟨a8,bad62,n,stepO0,stepO12,stepO2,stepO6,trivial⟩
                      ·exact FQ.f19 frk8 25 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c0,h,h3,pluspolar62,stepO1,stepO10,v,x,trivial⟩
                  ·exact FQ.f18 frk10 11 ⟨B.1,B.2,C,D,F,W,a8,b3,b8,c0,d9,h3,plusex0,pluspolar62,q,stepO1,stepO6,v,x,trivial⟩
                ·exact FQ.f19 frk8 26 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO1,stepO4,v,x,trivial⟩
               ·exact FQ.f19 frk8 27 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c0,h,h3,plusex0,pluspolar62,stepO1,stepO3,x,trivial⟩
             ·exact FQ.f17 frk4 8 ⟨bad62,c,h,n,stepO1,trivial⟩
            ·exact FQ.f20 frk17 11 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c,c0,h,h3,plusex0,pluspolar62,stepO0,v,x,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f23 frk20 2 ⟨A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk20 3 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (s+T+g₁) (-1) with stepO0|stepO0
           ·exact FQ.f27 frk23 0 ⟨A,C,D,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c3,d9,h,h3,n,old62,plusex0,pluspolar62,score62,stepO0,v,x,trivial⟩
           ·rcases oddGap64 (k+2*i-1*m) (0) with stepO1|stepO1
            ·rcases oddGap64 (d) (-1) with stepO2|stepO2
             ·rcases oddGap64 (i) (0) with stepO3|stepO3
              ·exact FQ.f25 frk5 31 ⟨A,C,D,E,F,G,I,U,V,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO2,stepO3,v,x,trivial⟩
              ·exact FQ.f24 frk16 11 ⟨C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,stepO2,stepO3,v,x,trivial⟩
             ·rcases oddGap64 (d) (0) with stepO3|stepO3
              ·rcases oddGap64 (i) (0) with stepO4|stepO4
               ·rcases oddGap64 (2*R-1*T-2*g+uu-2*P) (-2) with stepO5|stepO5
                ·exact FQ.f26 frk13 4 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO4,stepO5,v,trivial⟩
                ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO6|stepO6
                 ·exact FQ.f26 frk13 5 ⟨A,C,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO4,stepO6,v,x,trivial⟩
                 ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO7|stepO7
                  ·exact FQ.f26 frk13 6 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,score62,stepO4,stepO7,v,x,trivial⟩
                  ·rcases oddGap64 (a) (1) with stepO8|stepO8
                   ·rcases oddGap64 (g₁+5*P-1*exc) (0) with stepO9|stepO9
                    ·exact FQ.f24 frk16 12 ⟨E,F,G,U,U4,V,W,a8,b8,bad62,c,h,h3,n,p,plusex0,q,score62,stepO4,stepO9,v,x,trivial⟩
                    ·rcases oddGap64 (e+y+4*P) (1) with stepO10|stepO10
                     ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (4) with stepO11|stepO11
                      ·rcases oddGap64 (s-2*g₁+6*P-1*exc) (1) with stepO12|stepO12
                       ·rcases oddGap64 (i+y) (0) with stepO13|stepO13
                        ·exact FQ.f26 frk13 7 ⟨A,C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO12,stepO13,stepO2,stepO4,stepO9,v,trivial⟩
                        ·exact FQ.f24 frk16 13 ⟨C,E,F,G,I,U,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO10,stepO12,stepO13,stepO2,stepO9,v,trivial⟩
                       ·exact FQ.f25 frk24 0 ⟨C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO12,stepO2,stepO4,stepO5,stepO8,v,trivial⟩
                      ·exact FQ.f25 frk24 1 ⟨C,E,F,G,U,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO11,stepO2,stepO4,stepO5,stepO9,v,trivial⟩
                     ·exact FQ.f26 frk13 8 ⟨C,E,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO10,stepO2,stepO4,stepO5,stepO7,stepO9,v,trivial⟩
                   ·exact FQ.f25 frk24 2 ⟨A,C,D,E,F,G,I,U,V,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,score62,stepO4,stepO5,stepO8,v,x,trivial⟩
               ·rcases oddGap64 (a) (1) with stepO5|stepO5
                ·rcases oddGap64 (T+4*g₁-1*P) (-3) with stepO6|stepO6
                 ·exact FQ.f25 frk24 3 ⟨C,D,E,G,U,U4,W,a8,b3,b8,bad62,c,c3,h,h3,n,old62,plusex0,pluspolar62,q,stepO3,stepO5,stepO6,v,trivial⟩
                 ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO7|stepO7
                  ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO8|stepO8
                   ·exact FQ.f24 frk16 14 ⟨C,D,E,F,G,U,a8,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO8,v,x,trivial⟩
                   ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO9|stepO9
                    ·rcases oddGap64 (m-4*g₁-2*P) (0) with stepO10|stepO10
                     ·exact FQ.f24 frk16 15 ⟨C,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,stepO10,stepO2,stepO4,v,trivial⟩
                     ·rcases oddGap64 (π₀-16*g₁+4*P) (6) with stepO11|stepO11
                      ·exact FQ.f23 frk20 4 ⟨C,E,G,U,b3,b8,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,q,stepO10,stepO11,stepO4,v,x,trivial⟩
                      ·rcases oddGap64 (k-4*g₁-10*P) (-2) with stepO12|stepO12
                       ·exact FQ.f22 frk15 22 ⟨C,E,G,U,b3,bad62,c,c3,d9,h,n,old62,plusex0,pluspolar62,stepO10,stepO12,stepO2,stepO4,stepO6,v,trivial⟩
                       ·rcases oddGap64 (28*P-1*exc) (0) with stepO13|stepO13
                        ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO14|stepO14
                         ·exact FQ.f24 frk16 16 ⟨C,D,E,G,U,a8,b3,b8,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO11,stepO14,stepO4,v,x,trivial⟩
                         ·rcases oddGap64 (4*T+π₀) (-1) with stepO15|stepO15
                          ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO16|stepO16
                           ·exact FQ.f15 frk11 17 ⟨bad62,h,stepO16,stepO7,trivial⟩
                           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO17|stepO17
                            ·exact FQ.f15 frk11 18 ⟨bad62,h,n,stepO17,trivial⟩
                            ·exact FQ.f15 frk11 19 ⟨stepO1,stepO14,stepO16,stepO17,trivial⟩
                          ·exact FQ.f24 frk16 17 ⟨C,D,E,G,U,a8,b3,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO11,stepO15,stepO4,v,x,trivial⟩
                        ·exact FQ.f22 frk15 23 ⟨C,E,G,U,b3,bad62,c,c3,d9,n,old62,plusex0,pluspolar62,stepO1,stepO12,stepO13,stepO2,stepO4,stepO6,v,trivial⟩
                    ·exact FQ.f24 frk16 18 ⟨C,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO9,v,x,trivial⟩
                  ·exact FQ.f24 frk16 19 ⟨C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,d9,h,h3,old62,plusex0,pluspolar62,q,stepO4,stepO7,v,x,trivial⟩
                ·exact FQ.f24 frk16 20 ⟨C,D,E,F,G,U,a8,b3,b8,bad62,c,c3,h,h3,n,old62,plusex0,pluspolar62,q,stepO4,stepO5,v,x,trivial⟩
              ·exact FQ.f26 frk13 9 ⟨C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO3,v,trivial⟩
            ·exact FQ.f27 frk23 1 ⟨A,C,D,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,c3,d9,h3,n,old62,plusex0,pluspolar62,score62,stepO1,v,x,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f21 frk18 12 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
         ·exact FQ.f20 frk17 12 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd,trivial⟩
         ·rcases b0 with b0|b0
          ·rcases oddGap64 (o) (0) with stepO0|stepO0
           ·exact FQ.f24 frk16 21 ⟨C,F,L,Q9,U4,V,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
           ·rcases oddGap64 (i) (0) with stepO1|stepO1
            ·exact FQ.f24 frk16 22 ⟨C,F,M,U4,V,W,Xh,a0,a7,a8,b0,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,score62,stepO0,stepO1,trivial⟩
            ·exact FQ.f24 frk16 23 ⟨C,F,M,Q9,V,W,Xh,a7,a8,b0,b3,b8,bad62,c,c0,c3,d9,h3,n,plusex0,pluspolar62,q,q3,stepO1,x,trivial⟩
          ·rcases v with v|v
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·exact FQ.f24 frk16 24 ⟨A,C,F,I,M,W,a0,a7,a8,b3,b8,bad62,c,c0,c3,d9,e7,h,n,plusex0,pluspolar62,q3,stepO0,x,trivial⟩
            ·rcases oddGap64 (i) (0) with stepO1|stepO1
             ·rcases oddGap64 (d) (0) with stepO2|stepO2
              ·rcases oddGap64 (H) (0) with stepO3|stepO3
               ·exact FQ.f24 frk16 25 ⟨A,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,d9,h,h9,n,plusex0,pluspolar62,q,q3,stepO1,stepO3,x,trivial⟩
               ·rcases oddGap64 (P) (0) with stepO4|stepO4
                ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                 ·rcases oddGap64 (yr-1*uu) (0) with stepO6|stepO6
                  ·rcases oddGap64 (k-1*m) (0) with stepO7|stepO7
                   ·rcases oddGap64 (s+T+g₁) (-1) with stepO8|stepO8
                    ·exact FQ.f22 frk15 24 ⟨A,C,F,U4,W,a8,b0,b3,b8,bad62,h,h3,n,plusex0,pluspolar62,stepO1,stepO8,v,x,trivial⟩
                    ·rcases oddGap64 (yr) (-1) with stepO9|stepO9
                     ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO10|stepO10
                      ·rcases oddGap64 (yr) (-2) with stepO11|stepO11
                       ·exact FQ.f17 frk4 9 ⟨C,F,L,W,a7,a8,b3,b8,c3,pluspolar62,q,q3,stepO11,stepO7,x,trivial⟩
                       ·rcases oddGap64 (e) (0) with stepO12|stepO12
                        ·rcases oddGap64 (xr) (1) with stepO13|stepO13
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO14|stepO14
                          ·exact FQ.f23 frk20 5 ⟨A,D,I,U4,W,b1,bad62,c,h,h3,n,plusex0,q,stepO1,stepO11,stepO12,stepO13,stepO14,stepO3,stepO5,stepO6,v,x,trivial⟩
                          ·exact FQ.f17 frk4 10 ⟨C,F,L,W,a7,a8,b3,b8,c3,q,q3,stepO14,stepO7,stepO9,x,trivial⟩
                         ·exact FQ.f14 frk25 0 ⟨C,F,L,a7,a8,b3,b8,c3,pluspolar62,stepO13,stepO7,stepO9,trivial⟩
                        ·exact FQ.f22 frk15 25 ⟨A,C,I,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO12,stepO9,v,x,trivial⟩
                      ·exact FQ.f21 frk18 13 ⟨A,C,D,F,I,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO1,stepO10,stepO9,v,x,trivial⟩
                     ·rcases oddGap64 (yr) (0) with stepO10|stepO10
                      ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (1) with stepO11|stepO11
                       ·rcases oddGap64 (o) (0) with stepO12|stepO12
                        ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO13|stepO13
                         ·exact FQ.f16 frk7 18 ⟨A,C,F,I,U4,W,a8,b3,b8,h,stepO0,stepO1,stepO10,stepO12,stepO13,trivial⟩
                         ·exact FQ.f20 frk17 13 ⟨A,F,I,L,M,bad62,c,d9,h,n,p,plusex0,pluspolar62,stepO0,stepO11,stepO13,stepO5,stepO6,stepO9,x,trivial⟩
                        ·exact FQ.f21 frk18 14 ⟨F,L,W,b0,bad62,c,c0,d9,h,h3,h9,n,plusex0,stepO11,stepO12,stepO2,stepO5,stepO6,stepO9,v,trivial⟩
                       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (2) with stepO12|stepO12
                        ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (2) with stepO13|stepO13
                         ·rcases oddGap64 (R-1*g₁) (-1) with stepO14|stepO14
                          ·exact FQ.f21 frk18 15 ⟨A,C,F,M,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,stepO1,stepO11,stepO13,stepO14,stepO2,stepO4,trivial⟩
                          ·exact FQ.f22 frk15 26 ⟨A,C,I,L,M,U4,W,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,q,stepO11,stepO14,stepO9,x,trivial⟩
                         ·exact FQ.f21 frk18 16 ⟨C,F,L,M,a8,b0,b3,b8,bad62,c,d9,h,h3,h9,n,plusex0,stepO0,stepO12,stepO13,stepO9,trivial⟩
                        ·exact FQ.f22 frk15 27 ⟨A,C,F,L,W,a8,b0,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,q,stepO12,v,trivial⟩
                      ·exact FQ.f22 frk15 28 ⟨A,C,F,M,U4,W,a8,b0,b3,b8,bad62,c,c0,d9,h,n,plusex0,stepO1,stepO10,trivial⟩
                   ·exact FQ.f22 frk15 29 ⟨A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO7,v,x,trivial⟩
                  ·exact FQ.f22 frk15 30 ⟨A,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO6,v,x,trivial⟩
                 ·exact FQ.f22 frk15 31 ⟨A,C,D,F,I,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO1,stepO5,v,x,trivial⟩
                ·exact FQ.f24 frk16 26 ⟨A,C,F,I,L,M,U4,W,a7,a8,b3,b8,bad62,c,c0,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO4,trivial⟩
              ·exact FQ.f23 frk20 6 ⟨C,F,L,M,U4,W,a7,a8,b3,b8,bad62,c,c0,c3,h,h3,n,p,plusex0,pluspolar62,q,q3,stepO2,trivial⟩
             ·exact FQ.f23 frk20 7 ⟨C,F,M,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,h3,n,p,plusex0,pluspolar62,q,q3,stepO1,x,trivial⟩
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·exact FQ.f28 frk26 0 ⟨A,C,E,F,G,I,M,U,U4,V,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,n,plusex0,pluspolar62,q3,score62,stepO0,v,x,trivial⟩
            ·rcases oddGap64 (i) (0) with stepO1|stepO1
             ·rcases oddGap64 (R-1*g+zz-2*P) (-1) with stepO2|stepO2
              ·rcases oddGap64 (2*R-1*T-2*g+uu-2*P) (-2) with stepO3|stepO3
               ·exact FQ.f26 frk13 10 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO1,stepO3,v,trivial⟩
               ·rcases oddGap64 (4*d+i+y) (1) with stepO4|stepO4
                ·rcases oddGap64 (i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO5|stepO5
                 ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO6|stepO6
                  ·exact FQ.f24 frk16 27 ⟨A,C,F,I,M,U4,W,a7,a8,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q,q3,stepO6,x,trivial⟩
                  ·rcases oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-1) with stepO7|stepO7
                   ·rcases oddGap64 (z-1*i-1*y-4*P) (-1) with stepO8|stepO8
                    ·exact FQ.f26 frk13 11 ⟨C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,p,plusex0,pluspolar62,score62,stepO0,stepO1,stepO3,stepO5,stepO7,stepO8,v,trivial⟩
                    ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                     ·rcases oddGap64 (y+4*P) (0) with stepO10|stepO10
                      ·exact FQ.f26 frk13 12 ⟨A,C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO10,stepO2,v,x,trivial⟩
                      ·rcases oddGap64 (i+4*P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (i+4*R-2*T-4*g+2*uu+y) (-2) with stepO12|stepO12
                        ·exact FQ.f26 frk13 13 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO10,stepO12,stepO3,v,trivial⟩
                        ·rcases oddGap64 (z+i+4*R-2*T-4*g+2*uu+y) (-1) with stepO13|stepO13
                         ·exact FQ.f26 frk13 14 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO10,stepO12,stepO13,stepO2,stepO8,v,trivial⟩
                         ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO14|stepO14
                          ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (-1) with stepO15|stepO15
                           ·exact FQ.f18 frk10 12 ⟨A,bad62,h,h3,stepO14,stepO15,stepO7,stepO9,trivial⟩
                           ·rcases oddGap64 (4*d-1*z+i+y) (-1) with stepO16|stepO16
                            ·exact FQ.f26 frk13 15 ⟨A,C,E,F,G,U,U4,V,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO0,stepO10,stepO11,stepO12,stepO16,stepO2,v,trivial⟩
                            ·rcases oddGap64 (b) (0) with stepO17|stepO17
                             ·rcases oddGap64 (rB) (0) with stepO18|stepO18
                              ·exact FQ.f26 frk13 16 ⟨A,C,E,F,G,I,U,U4,V,a8,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO18,v,trivial⟩
                              ·rcases oddGap64 (rC) (0) with stepO19|stepO19
                               ·exact FQ.f26 frk13 17 ⟨C,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO19,stepO6,v,trivial⟩
                               ·rcases oddGap64 (exc) (0) with stepO20|stepO20
                                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO21|stepO21
                                 ·exact FQ.f15 frk11 20 ⟨bad62,h,n,stepO21,trivial⟩
                                 ·rcases oddGap64 (g₁) (0) with stepO22|stepO22
                                  ·exact FQ.f24 frk16 28 ⟨A,E,G,I,M,U,U4,V,W,a7,bad62,c,c3,d9,h3,n,plusex0,q3,score62,stepO1,stepO10,stepO22,stepO4,v,trivial⟩
                                  ·exact FQ.f24 frk16 29 ⟨C,E,F,G,I,U,U4,W,a8,b3,b8,c,d9,h,plusex0,pluspolar62,stepO10,stepO12,stepO21,stepO22,v,x,trivial⟩
                                ·exact FQ.f26 frk13 18 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,pluspolar62,score62,stepO1,stepO10,stepO12,stepO20,v,trivial⟩
                             ·exact FQ.f26 frk13 19 ⟨C,E,F,G,I,U,U4,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO17,stepO6,v,trivial⟩
                          ·exact FQ.f26 frk13 20 ⟨C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO1,stepO10,stepO12,stepO14,v,trivial⟩
                       ·exact FQ.f25 frk24 4 ⟨C,E,F,G,U,U4,V,W,a8,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO11,stepO3,stepO6,v,trivial⟩
                     ·exact FQ.f25 frk24 5 ⟨C,E,F,G,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO1,stepO3,stepO9,v,x,trivial⟩
                   ·exact FQ.f26 frk13 21 ⟨C,E,F,G,I,U,U4,V,W,a8,b8,bad62,c,h,n,plusex0,pluspolar62,score62,stepO1,stepO4,stepO5,stepO6,stepO7,v,x,trivial⟩
                 ·exact FQ.f26 frk13 22 ⟨C,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO2,stepO3,stepO5,v,trivial⟩
                ·exact FQ.f26 frk13 23 ⟨C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO4,v,trivial⟩
              ·exact FQ.f24 frk16 30 ⟨C,F,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,n,p,plusex0,pluspolar62,q,score62,stepO1,stepO2,v,x,trivial⟩
             ·exact FQ.f26 frk13 24 ⟨C,E,F,G,U,W,a7,a8,b3,b8,bad62,c,c0,c3,d9,h,h3,n,old62,p,plusex0,pluspolar62,q,q3,stepO1,v,x,trivial⟩
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f23 frk20 8 ⟨C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,d9,h,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk18 17 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,j,n,old62,plusex0,q3,v,x,xrOdd,trivial⟩
          ·rcases oddGap64 (w) (0) with stepO0|stepO0
           ·exact FQ.f20 frk17 14 ⟨D,L,U4,a0,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd,trivial⟩
           ·exact FQ.f21 frk18 18 ⟨C,D,L,U4,a0,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f24 frk16 31 ⟨C,D,E,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk18 19 ⟨A,I,L,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,first63,old62,plusex0,pluspolar62,q3,x,xrOdd,trivial⟩
          ·rcases oddGap64 (l) (0) with stepO0|stepO0
           ·exact FQ.f23 frk20 9 ⟨D,E,G,L,U,U4,a0,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,q,stepO0,v,x,xrOdd,trivial⟩
           ·exact FQ.f24 frk27 0 ⟨C,D,E,G,L,U,U4,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f23 frk20 10 ⟨C,D,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk20 11 ⟨C,D,L,Q9,U4,V,a1,a5,a8,b3,b8,bad62,c,c0,c1,d9,first63,n,p,plusex0,pluspolar62,q,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk20 12 ⟨C,D,L,M,U4,a0,a7,a8,b3,b8,bad62,c,c0,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk17 15 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 19 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases oddGap64 (R) (0) with stepO0|stepO0
        ·rcases oddGap64 (g) (0) with stepO1|stepO1
         ·exact FQ.f23 frk20 13 ⟨C,E,F,G,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,stepO0,stepO1,x,xrOdd,trivial⟩
         ·rcases oddGap64 (g₁-2*P-2*exc) (-1) with stepO2|stepO2
          ·exact FQ.f23 frk20 14 ⟨A,C,D,E,G,I,V,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,stepO0,stepO2,trivial⟩
          ·rcases oddGap64 (y+4*P) (1) with stepO3|stepO3
           ·rcases oddGap64 (z-1*i-1*y-4*P) (-1) with stepO4|stepO4
            ·exact FQ.f24 frk27 1 ⟨A,C,D,E,F,G,I,M,Q9,V,a8,b8,bad62,c,c0,h,n,p,plusex0,pluspolar62,score62,stepO3,stepO4,x,xrOdd,trivial⟩
            ·rcases oddGap64 (a) (1) with stepO5|stepO5
             ·rcases oddGap64 (2*o+i+y) (1) with stepO6|stepO6
              ·rcases oddGap64 (zz-2*g₁-1*P) (-1) with stepO7|stepO7
               ·exact FQ.f23 frk20 15 ⟨A,C,E,F,G,I,V,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,stepO0,stepO1,stepO3,stepO4,stepO7,x,trivial⟩
               ·rcases oddGap64 (o-2*z-2*R+2*g-4*g₁) (0) with stepO8|stepO8
                ·rcases oddGap64 (g-3*exc) (1) with stepO9|stepO9
                 ·rcases oddGap64 (m-4*exc) (0) with stepO10|stepO10
                  ·exact FQ.f23 frk20 16 ⟨C,E,F,G,Q9,V,a8,b8,bad62,c,d9,first63,h,h3,n,p,q,score62,stepO0,stepO10,stepO2,x,xrOdd,trivial⟩
                  ·rcases oddGap64 (rB-2*exc) (1) with stepO11|stepO11
                   ·rcases oddGap64 (yr-1*zz+y+7*P+rB-1*exc) (1) with stepO12|stepO12
                    ·exact FQ.f24 frk27 2 ⟨A,C,E,F,G,M,V,a8,b8,bad62,c,c0,d9,h,n,pluspolar62,q,score62,stepO0,stepO1,stepO10,stepO12,stepO2,x,xrOdd,trivial⟩
                    ·rcases oddGap64 (m+2*y+4*P-2*rB) (1) with stepO13|stepO13
                     ·rcases oddGap64 (s+yr-1*zz+4*y+16*P-2*exc) (4) with stepO14|stepO14
                      ·exact FQ.f24 frk27 3 ⟨A,E,F,G,L,M,V,a8,b8,bad62,c,c0,d9,first63,h,n,stepO0,stepO1,stepO10,stepO11,stepO12,stepO14,stepO2,stepO7,stepO8,trivial⟩
                      ·rcases oddGap64 (3*i-2*m-1*y+4*P+4*rB) (1) with stepO15|stepO15
                       ·rcases oddGap64 (3*z-3*i+2*m+y-4*P-4*rB) (2) with stepO16|stepO16
                        ·rcases oddGap64 (m-4*g₁-2*P) (0) with stepO17|stepO17
                         ·exact FQ.f23 frk20 17 ⟨A,C,F,V,a8,b8,bad62,c,c0,d9,first63,h,n,score62,stepO1,stepO11,stepO13,stepO14,stepO15,stepO17,stepO4,stepO7,stepO9,x,trivial⟩
                         ·rcases oddGap64 (yr-1*zz+2*y+9*P+exc) (2) with stepO18|stepO18
                          ·rcases oddGap64 (2*yr-1*zz+6*y+25*P-2*exc) (5) with stepO19|stepO19
                           ·exact FQ.f23 frk20 18 ⟨A,D,E,G,M,a8,b8,bad62,c,h,n,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO16,stepO19,stepO2,stepO5,stepO7,stepO9,trivial⟩
                           ·rcases oddGap64 (T-3*yr+3*zz-15*y-65*P+exc) (-16) with stepO20|stepO20
                            ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO21|stepO21
                             ·exact FQ.f23 frk20 19 ⟨A,C,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,p,stepO1,stepO11,stepO12,stepO15,stepO16,stepO21,stepO9,trivial⟩
                             ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO22|stepO22
                              ·exact FQ.f23 frk20 20 ⟨A,E,F,L,M,V,a8,b8,bad62,c,h,n,pluspolar62,score62,stepO0,stepO1,stepO18,stepO20,stepO22,stepO4,stepO5,stepO7,stepO8,stepO9,trivial⟩
                              ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO23|stepO23
                               ·rcases oddGap64 (k-2*d+2*z-2*P-2*rB) (1) with stepO24|stepO24
                                ·rcases oddGap64 (4*l+10*s-1*a-4*d+z-25*i+8*b+2*R-1*T-2*w-12*m-4*P) (-1) with stepO25|stepO25
                                 ·exact FQ.f23 frk20 21 ⟨D,F,M,V,a8,b8,bad62,c,d9,h,p,stepO1,stepO11,stepO13,stepO15,stepO17,stepO18,stepO2,stepO20,stepO23,stepO25,stepO4,stepO9,trivial⟩
                                 ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO26|stepO26
                                  ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO27|stepO27
                                   ·exact FQ.f24 frk27 4 ⟨D,E,G,V,a8,b8,bad62,c,d9,n,p,score62,stepO1,stepO11,stepO13,stepO15,stepO18,stepO19,stepO2,stepO22,stepO25,stepO27,stepO4,stepO8,stepO9,trivial⟩
                                   ·rcases oddGap64 (w+2*g+2*m+3*yr-5*zz+2*y+15*P-3*exc) (5) with stepO28|stepO28
                                    ·rcases oddGap64 (yy) (0) with stepO29|stepO29
                                     ·exact FQ.f22 frk28 0 ⟨I,L,V,bad62,first63,score62,stepO0,stepO1,stepO10,stepO11,stepO12,stepO17,stepO19,stepO21,stepO25,stepO26,stepO28,stepO29,stepO4,stepO5,stepO6,stepO8,x,trivial⟩
                                     ·exact FQ.f24 frk27 5 ⟨A,C,D,F,I,L,M,a8,b8,bad62,c,c0,d9,first63,stepO1,stepO11,stepO12,stepO15,stepO16,stepO22,stepO25,stepO27,stepO29,stepO8,stepO9,trivial⟩
                                    ·exact FQ.f23 frk20 22 ⟨A,F,a8,b8,bad62,c,d9,p,score62,stepO1,stepO11,stepO13,stepO15,stepO16,stepO17,stepO18,stepO19,stepO2,stepO20,stepO24,stepO27,stepO28,stepO8,stepO9,trivial⟩
                                  ·exact FQ.f24 frk27 6 ⟨C,E,F,G,I,L,a8,b8,c,c0,first63,p,stepO0,stepO1,stepO11,stepO15,stepO17,stepO19,stepO24,stepO25,stepO26,stepO4,stepO6,stepO8,trivial⟩
                                ·exact FQ.f22 frk28 1 ⟨A,C,D,I,L,M,a8,b8,bad62,c,c0,n,stepO1,stepO11,stepO15,stepO16,stepO17,stepO19,stepO24,stepO7,stepO9,x,trivial⟩
                               ·exact FQ.f22 frk28 2 ⟨F,I,M,a8,b8,bad62,c,d9,h,n,p,pluspolar62,stepO0,stepO1,stepO15,stepO16,stepO17,stepO18,stepO20,stepO23,stepO7,stepO9,x,trivial⟩
                            ·exact FQ.f22 frk28 3 ⟨A,D,L,M,a8,b8,bad62,c,c0,d9,h,n,q,stepO1,stepO11,stepO12,stepO14,stepO16,stepO17,stepO19,stepO20,stepO9,x,trivial⟩
                          ·exact FQ.f23 frk20 23 ⟨A,D,E,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,p,stepO1,stepO11,stepO16,stepO17,stepO18,stepO2,stepO3,trivial⟩
                        ·exact FQ.f23 frk20 24 ⟨A,D,E,F,G,L,M,a8,b8,bad62,c,c0,h,h3,n,pluspolar62,q,stepO13,stepO14,stepO16,stepO5,stepO9,x,xrOdd,trivial⟩
                       ·exact FQ.f23 frk20 25 ⟨A,F,M,V,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,stepO1,stepO10,stepO11,stepO14,stepO15,stepO2,stepO4,stepO7,stepO9,trivial⟩
                     ·exact FQ.f23 frk20 26 ⟨A,E,F,G,I,L,M,a8,b8,bad62,c,c0,h,h3,n,p,pluspolar62,stepO12,stepO13,stepO3,stepO8,stepO9,xrOdd,trivial⟩
                   ·exact FQ.f23 frk20 27 ⟨C,D,E,F,G,L,M,Q9,V,a8,b8,bad62,c,c0,first63,h3,n,pluspolar62,q,stepO1,stepO11,stepO5,stepO9,x,trivial⟩
                 ·exact FQ.f22 frk28 4 ⟨A,C,E,F,G,I,L,M,a8,b8,bad62,c,c0,d9,h,n,plusex0,q,stepO9,x,trivial⟩
                ·exact FQ.f23 frk20 28 ⟨A,C,D,E,F,G,M,V,a8,b8,bad62,c,c0,h,n,plusex0,pluspolar62,q,score62,stepO1,stepO4,stepO5,stepO8,x,trivial⟩
              ·exact FQ.f22 frk28 5 ⟨C,E,F,G,I,L,M,a8,b8,bad62,c,c0,h,h3,n,plusex0,q,stepO1,stepO5,stepO6,x,trivial⟩
             ·exact FQ.f23 frk20 29 ⟨A,C,E,F,G,M,V,a5,a8,b8,bad62,c,c0,h,h3,n,plusex0,pluspolar62,q,score62,stepO1,stepO4,stepO5,x,trivial⟩
           ·exact FQ.f23 frk20 30 ⟨A,C,E,F,G,I,L,M,V,a8,b8,bad62,c,c0,d9,first63,h,n,plusex0,pluspolar62,stepO0,stepO2,stepO3,x,trivial⟩
        ·exact FQ.f23 frk20 31 ⟨A,C,D,E,F,G,I,L,M,Q9,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,stepO0,x,xrOdd,trivial⟩
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases U4 with U4|U4
      ·rcases C with C|C
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f21 frk18 20 ⟨C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
         ·exact FQ.f22 frk28 6 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO0|stepO0
          ·exact FQ.f15 frk11 21 ⟨bad62,h,n,stepO0,trivial⟩
          ·exact FQ.f22 frk28 7 ⟨C,F,Q9,U4,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,e2,h,old62,plusaug20,plusex0,pluspolar62,stepO0,v,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f24 frk27 7 ⟨C,D,E,F,G,Q9,U,V,W,a0,a8,b3,b8,bad62,c,d9,e2,h,n,p,plusex0,pluspolar62,score62,v,trivial⟩
         ·exact FQ.f22 frk28 8 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
         ·rcases oddGap64 (P) (0) with stepO0|stepO0
          ·exact FQ.f25 frk24 6 ⟨C,E,F,G,Q9,U,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,e2,h,n,old62,plusex0,pluspolar62,stepO0,v,trivial⟩
          ·exact FQ.f24 frk27 8 ⟨C,D,E,F,G,U,V,Xh,a5,a8,b3,b8,bad62,c,d9,e2,h,n,plusex0,pluspolar62,score62,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f19 frk8 28 ⟨C,D,E,G,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f21 frk18 21 ⟨C,D,E,G,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,pluspolar62,trivial⟩
        ·exact FQ.f24 frk27 9 ⟨C,D,E,F,G,M,Q9,U4,V,W,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f15 frk11 22 ⟨L,Q9,U4,a0,a5,bad62,c,c3,d9,e7,old62,plusex0,xrOdd,trivial⟩
       ·exact FQ.f17 frk4 11 ⟨L,Q9,U4,V,Xh,a0,a1,a5,bad62,c,c1,d9,first63,h,p,plusex0,xrOdd,trivial⟩
       ·rcases v with v|v
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·exact FQ.f21 frk18 22 ⟨D,F,M,Q9,V,W,a0,a5,a8,b8,bad62,c,c1,d9,n,p,plusex0,pluspolar62,q,score62,stepO0,v,trivial⟩
         ·exact FQ.f20 frk17 16 ⟨D,F,U4,a0,a5,a8,b8,bad62,c,c3,d9,e7,h,old62,plusex0,pluspolar62,q,stepO0,xrOdd,trivial⟩
        ·exact FQ.f24 frk27 10 ⟨D,E,F,G,Q9,U,U4,V,Xh,a0,a5,a8,b8,bad62,c,d9,n,p,plusex0,pluspolar62,q,score62,v,xrOdd,trivial⟩
     ·rcases C with C|C
      ·rcases q3 with q3|q3
       ·rcases v with v|v
        ·rcases c with c|c|c
         ·exact FQ.f22 frk28 9 ⟨A,C,D,I,Q9,V,Xh,b1,b3,bad62,c,d9,e2,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk29 0 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·exact FQ.f22 frk28 10 ⟨D,F,Q9,V,W,a0,a5,a8,b8,bad62,c,c1,c3,d9,n,old62,plusex0,pluspolar62,q,score62,stepO0,v,x,trivial⟩
          ·exact FQ.f20 frk17 17 ⟨D,F,Q9,a5,a8,b8,bad62,c,c3,d9,e7,h3,old62,plusex0,pluspolar62,q,stepO0,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f22 frk28 11 ⟨C,D,E,G,Q9,U,V,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk29 1 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
         ·rcases oddGap64 (i) (0) with stepO0|stepO0
          ·exact FQ.f23 frk29 2 ⟨D,E,F,G,U,V,a5,a8,b8,bad62,c,d9,e2,n,plusex0,pluspolar62,q,score62,stepO0,v,x,trivial⟩
          ·exact FQ.f24 frk27 11 ⟨C,D,E,F,G,Q9,U,a5,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,q,stepO0,v,x,xrOdd,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f21 frk18 23 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
        ·exact FQ.f20 frk17 18 ⟨C,D,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h3,n,p,plusex0,pluspolar62,q,score62,x,xrOdd,trivial⟩
        ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO0|stepO0
         ·exact FQ.f22 frk28 12 ⟨D,F,M,Q9,V,W,Xh,a8,b1,b8,bad62,c,c0,c3,first63,h,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
         ·rcases oddGap64 (2*z-2*i+m-4*P-2*rB) (-1) with stepO1|stepO1
          ·exact FQ.f24 frk27 12 ⟨C,D,F,M,Q9,V,Xh,a5,a7,a8,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q3,score62,stepO1,x,trivial⟩
          ·rcases oddGap64 (i) (0) with stepO2|stepO2
           ·exact FQ.f22 frk28 13 ⟨D,F,M,V,Xh,a5,a7,a8,b8,bad62,c,c3,d9,first63,plusex0,pluspolar62,q,q3,score62,stepO1,stepO2,x,trivial⟩
           ·exact FQ.f24 frk27 13 ⟨C,D,F,M,Q9,V,Xh,a7,a8,b3,b8,bad62,c,c0,c3,d9,h3,n,plusex0,pluspolar62,q,q3,stepO2,x,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk17 19 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 20 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f23 frk29 3 ⟨C,D,E,F,G,M,Q9,V,a5,a8,b8,bad62,c,d9,first63,h,h3,n,plusex0,pluspolar62,q,score62,x,xrOdd,trivial⟩
    ·rcases Q9 with Q9|Q9
     ·rcases v with v|v
      ·rcases C with C|C
       ·rcases c with c|c|c
        ·exact FQ.f21 frk18 24 ⟨C,F,Q9,V,W,Xh,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,score62,v,trivial⟩
        ·exact FQ.f22 frk28 14 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62,x,trivial⟩
        ·rcases oddGap64 (g) (0) with stepO0|stepO0
         ·rcases oddGap64 (s) (1) with stepO1|stepO1
          ·rcases oddGap64 (3*l+6*s+d-2*o-10*i+2*R-2*H-2*w-7*m-3*P) (-1) with stepO2|stepO2
           ·exact FQ.f23 frk29 4 ⟨C,F,Q9,V,W,a0,a5,a8,b3,b8,bad62,c,c0,c3,d9,h,n,plusex0,pluspolar62,score62,stepO1,stepO2,v,trivial⟩
           ·rcases oddGap64 (g+P) (0) with stepO3|stepO3
            ·rcases oddGap64 (g) (-1) with stepO4|stepO4
             ·exact FQ.f23 frk29 5 ⟨C,F,V,W,Xh,a0,a5,a8,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,pluspolar62,q,score62,stepO2,stepO4,v,trivial⟩
             ·exact FQ.f22 frk28 15 ⟨C,D,F,M,Q9,W,a0,a5,a8,b3,b8,bad62,c,c3,d9,n,old62,plusex0,q,stepO2,stepO3,stepO4,v,trivial⟩
            ·exact FQ.f23 frk29 6 ⟨C,D,F,M,V,W,a5,a8,b3,b8,bad62,c,c3,d9,e2,n,old62,plusex0,pluspolar62,score62,stepO0,stepO2,stepO3,v,trivial⟩
          ·exact FQ.f22 frk28 16 ⟨C,D,F,Q9,V,W,a5,a8,b3,b8,bad62,c,c0,d9,h,n,plusex0,pluspolar62,q,score62,stepO0,stepO1,v,trivial⟩
         ·exact FQ.f22 frk28 17 ⟨C,D,F,M,Q9,W,a0,a8,b3,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,pluspolar62,q,stepO0,v,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk17 20 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
        ·exact FQ.f22 frk28 18 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
        ·exact FQ.f24 frk27 14 ⟨C,D,E,G,Q9,V,W,a0,a8,b8,bad62,c,c3,d9,e2,first63,h,n,old62,p,plusex0,q,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f21 frk18 25 ⟨A,E,G,I,L,Q9,U,V,W,Xh,a0,bad62,c,d9,e2,h,n,p,plusex0,v,trivial⟩
       ·exact FQ.f17 frk4 12 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
       ·rcases oddGap64 (2*d+z-1*i+e-1*m+4*g₁) (0) with stepO0|stepO0
        ·rcases oddGap64 (H) (0) with stepO1|stepO1
         ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO2|stepO2
          ·exact FQ.f25 frk24 7 ⟨D,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO2,v,trivial⟩
          ·rcases oddGap64 (2*z+2*i+4*R-4*H-1*m+2*xr) (-1) with stepO3|stepO3
           ·exact FQ.f26 frk13 25 ⟨D,E,G,Q9,U,V,W,Xh,a8,b1,b8,bad62,c,c3,h,n,old62,p,plusex0,q,stepO1,stepO3,v,trivial⟩
           ·rcases oddGap64 (7*k-3*l-6*s-1*d+2*o+24*i-2*R+2*H+2*w+3*P) (0) with stepO4|stepO4
            ·rcases oddGap64 (4*i-1*e+4*m-1*π₀) (0) with stepO5|stepO5
             ·rcases oddGap64 (b) (0) with stepO6|stepO6
              ·rcases oddGap64 (g₁) (0) with stepO7|stepO7
               ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (0) with stepO8|stepO8
                ·rcases oddGap64 (yy) (0) with stepO9|stepO9
                 ·rcases oddGap64 (rC) (0) with stepO10|stepO10
                  ·exact FQ.f25 frk24 8 ⟨D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO10,v,trivial⟩
                  ·rcases oddGap64 (i) (0) with stepO11|stepO11
                   ·exact FQ.f25 frk24 9 ⟨D,E,F,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,d9,h,n,old62,p,plusex0,score62,stepO1,stepO11,v,trivial⟩
                   ·rcases oddGap64 (exc) (0) with stepO12|stepO12
                    ·rcases oddGap64 (H) (-1) with stepO13|stepO13
                     ·exact FQ.f25 frk24 10 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,d9,h,n,old62,p,plusaug20,plusex0,q,stepO13,v,trivial⟩
                     ·rcases oddGap64 (a-1*z) (0) with stepO14|stepO14
                      ·rcases oddGap64 (8*k-3*l-8*s+2*a+2*d+o-2*z+28*i-2*R+2*w+4*P+2*exc) (-2) with stepO15|stepO15
                       ·exact FQ.f25 frk24 11 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO15,v,trivial⟩
                       ·rcases oddGap64 (d-1*P) (-1) with stepO16|stepO16
                        ·exact FQ.f25 frk24 12 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,stepO1,stepO16,v,trivial⟩
                        ·rcases oddGap64 (s+T+g₁) (-1) with stepO17|stepO17
                         ·exact FQ.f25 frk24 13 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO17,v,trivial⟩
                         ·rcases oddGap64 (w+yr-1*zz) (-1) with stepO18|stepO18
                          ·rcases oddGap64 (k+2*i-1*m) (0) with stepO19|stepO19
                           ·rcases oddGap64 (4*T+π₀) (-1) with stepO20|stepO20
                            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO21|stepO21
                             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO22|stepO22
                              ·exact FQ.f15 frk11 23 ⟨bad62,h,stepO21,stepO22,trivial⟩
                              ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO23|stepO23
                               ·exact FQ.f15 frk11 24 ⟨bad62,h,n,stepO23,trivial⟩
                               ·exact FQ.f15 frk11 25 ⟨stepO15,stepO19,stepO22,stepO23,trivial⟩
                             ·rcases oddGap64 (P) (1) with stepO22|stepO22
                              ·rcases oddGap64 (T) (-4) with stepO23|stepO23
                               ·rcases oddGap64 (l-1*xr+2*yr-2*zz+2*P) (-2) with stepO24|stepO24
                                ·rcases oddGap64 (s-1*P-1*exc) (3) with stepO25|stepO25
                                 ·exact FQ.f24 frk27 15 ⟨D,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,d9,h,old62,plusex0,q,stepO1,stepO11,stepO23,stepO24,stepO25,stepO7,v,trivial⟩
                                 ·exact FQ.f14 frk25 1 ⟨Q9,W,a0,p,plusaug20,q,stepO13,stepO14,stepO15,stepO22,stepO25,stepO4,trivial⟩
                                ·exact FQ.f24 frk27 16 ⟨D,E,G,Q9,W,a8,b1,b8,bad62,c,d9,old62,plusaug20,plusex0,q,stepO19,stepO21,stepO22,stepO23,stepO24,stepO7,trivial⟩
                               ·exact FQ.f25 frk24 14 ⟨D,E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,old62,plusex0,q,stepO1,stepO21,stepO23,v,trivial⟩
                              ·exact FQ.f25 frk24 15 ⟨D,E,F,G,U,V,Xh,a5,a7,a8,b8,c,h,h3,p,plusaug20,plusex0,stepO13,stepO16,stepO21,stepO22,stepO3,stepO4,v,trivial⟩
                            ·exact FQ.f25 frk24 16 ⟨D,E,G,Q9,U,V,W,Xh,a8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO20,v,trivial⟩
                           ·exact FQ.f25 frk24 17 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,n,old62,p,plusex0,q,stepO1,stepO19,v,trivial⟩
                          ·exact FQ.f24 frk27 17 ⟨D,E,G,Q9,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO18,trivial⟩
                      ·exact FQ.f26 frk13 26 ⟨D,E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO1,stepO14,stepO3,v,trivial⟩
                    ·exact FQ.f25 frk24 18 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,q,stepO1,stepO12,v,trivial⟩
                 ·exact FQ.f25 frk24 19 ⟨D,E,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO9,v,trivial⟩
                ·exact FQ.f26 frk13 27 ⟨E,G,Q9,U,V,W,Xh,a7,a8,b8,bad62,c,c3,n,old62,p,plusex0,q,stepO0,stepO1,stepO3,stepO8,v,trivial⟩
               ·exact FQ.f25 frk24 20 ⟨D,E,F,G,Q9,U,V,W,Xh,a0,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,stepO7,v,trivial⟩
              ·exact FQ.f25 frk24 21 ⟨D,E,G,Q9,U,W,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusaug20,plusex0,q,score62,stepO6,v,trivial⟩
             ·exact FQ.f25 frk24 22 ⟨D,E,G,Q9,U,V,W,Xh,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,stepO1,stepO5,v,trivial⟩
            ·exact FQ.f25 frk24 23 ⟨D,E,G,Q9,U,V,W,Xh,a8,b8,bad62,c,c3,d9,h,n,p,plusex0,q,stepO1,stepO4,v,trivial⟩
         ·exact FQ.f25 frk24 24 ⟨D,E,G,Q9,U,V,W,a0,a5,a8,b8,bad62,c,c3,d9,e2,h,n,old62,p,plusex0,score62,stepO1,v,trivial⟩
        ·exact FQ.f25 frk24 25 ⟨E,G,Q9,U,V,W,Xh,a0,a5,a8,b8,bad62,c,c3,d9,h,n,old62,p,plusex0,q,score62,stepO0,v,trivial⟩
     ·rcases C with C|C
      ·rcases U4 with U4|U4
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f24 frk27 18 ⟨A,C,F,I,Q9,V,a8,b1,b3,b8,bad62,c,d9,e2,first63,h,n,old62,p,plusex0,q3,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk29 7 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases B with B|B|B
           ·rcases oddGap64 (d) (0) with stepO0|stepO0
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
             ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO2|stepO2
              ·exact FQ.f22 frk28 19 ⟨A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q,q3,stepO2,v,x,trivial⟩
              ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO3|stepO3
               ·rcases oddGap64 (R-1*g₁) (0) with stepO4|stepO4
                ·rcases oddGap64 (H) (0) with stepO5|stepO5
                 ·rcases oddGap64 (z) (0) with stepO6|stepO6
                  ·exact FQ.f22 frk28 20 ⟨A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,j,plusex0,pluspolar62,q,q3,stepO3,stepO6,v,x,trivial⟩
                  ·rcases oddGap64 (exc) (0) with stepO7|stepO7
                   ·rcases oddGap64 (d) (-1) with stepO8|stepO8
                    ·exact FQ.f7 frk30 0 ⟨A,B,F,I,d9,e7,stepO6,stepO8,trivial⟩
                    ·rcases oddGap64 (2*R-2*g₁+2*P-1*rB) (-1) with stepO9|stepO9
                     ·rcases oddGap64 (s+T+g₁) (-1) with stepO10|stepO10
                      ·exact FQ.f17 frk4 13 ⟨bad62,h,n,stepO10,stepO2,trivial⟩
                      ·rcases oddGap64 (P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (xr) (-2) with stepO12|stepO12
                        ·exact FQ.f22 frk28 21 ⟨A,B,C,F,I,W,a8,b1,b3,b8,e7,h,h3,j,plusex0,pluspolar62,q,stepO12,stepO3,stepO4,v,x,trivial⟩
                        ·rcases oddGap64 (yr-1*uu) (0) with stepO13|stepO13
                         ·rcases oddGap64 (R-1*g₁) (-1) with stepO14|stepO14
                          ·exact FQ.f22 frk28 22 ⟨A,B,C,F,I,a8,b1,b3,b8,e7,h,h3,j,plusex0,pluspolar62,q3,stepO11,stepO14,stepO3,v,xrOdd,trivial⟩
                          ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO15|stepO15
                           ·exact FQ.f15 frk11 26 ⟨bad62,h,stepO1,stepO15,trivial⟩
                           ·rcases oddGap64 (k-1*m) (0) with stepO16|stepO16
                            ·rcases oddGap64 (w+yr+rB) (0) with stepO17|stepO17
                             ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO18|stepO18
                              ·rcases oddGap64 (4*l+2*m-1*π₀-4*xr+8*yr-4*uu) (0) with stepO19|stepO19
                               ·exact FQ.f23 frk29 8 ⟨A,C,D,F,I,L,a7,a8,h3,plusex0,pluspolar62,q3,stepO15,stepO16,stepO18,stepO19,stepO3,stepO4,stepO5,stepO8,stepO9,v,trivial⟩
                               ·rcases oddGap64 (8*l-1*π₀-8*xr+16*yr-8*uu) (1) with stepO20|stepO20
                                ·exact FQ.f22 frk28 23 ⟨A,B,C,D,I,L,U4,W,b3,b8,h,h3,plusex0,pluspolar62,q3,stepO15,stepO19,stepO20,stepO3,stepO4,v,x,trivial⟩
                                ·rcases oddGap64 (l-2*g₁) (-1) with stepO21|stepO21
                                 ·exact FQ.f22 frk28 24 ⟨A,F,I,M,U4,a8,b3,b8,d9,h,plusex0,q,stepO12,stepO13,stepO15,stepO16,stepO17,stepO20,stepO21,stepO3,stepO6,x,trivial⟩
                                 ·rcases oddGap64 (o) (0) with stepO22|stepO22
                                  ·exact FQ.f22 frk28 25 ⟨B,F,U4,b1,b3,b8,h,j,n,stepO0,stepO11,stepO12,stepO13,stepO14,stepO17,stepO2,stepO20,stepO21,stepO22,stepO6,stepO7,trivial⟩
                                  ·rcases oddGap64 (l-2*g₁) (0) with stepO23|stepO23
                                   ·exact FQ.f22 frk28 26 ⟨C,F,L,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,q3,stepO15,stepO22,stepO23,stepO3,v,x,trivial⟩
                                   ·exact FQ.f22 frk28 27 ⟨B,F,b1,b3,b8,e7,h,j,n,stepO0,stepO12,stepO13,stepO14,stepO17,stepO2,stepO20,stepO23,stepO6,stepO7,stepO9,trivial⟩
                              ·exact FQ.f22 frk28 28 ⟨A,B,C,D,F,I,U4,W,a8,b1,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO18,stepO3,v,x,trivial⟩
                             ·exact FQ.f22 frk28 29 ⟨A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO17,stepO3,x,trivial⟩
                            ·exact FQ.f15 frk11 27 ⟨L,bad62,n,stepO1,stepO16,trivial⟩
                         ·exact FQ.f22 frk28 30 ⟨A,B,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,plusex0,pluspolar62,q3,stepO12,stepO13,stepO3,v,x,trivial⟩
                       ·exact FQ.f20 frk17 21 ⟨A,B,C,D,F,I,M,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO11,stepO3,stepO8,stepO9,trivial⟩
                     ·exact FQ.f20 frk17 22 ⟨A,B,C,D,F,I,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,stepO3,stepO4,stepO8,stepO9,v,trivial⟩
                   ·exact FQ.f22 frk28 31 ⟨A,B,C,D,F,I,U4,W,a8,b1,b3,b8,h,h3,j,pluspolar62,q,q3,stepO3,stepO7,v,x,trivial⟩
                 ·exact FQ.f22 frk31 0 ⟨A,C,D,F,I,U4,W,a8,b1,b3,b8,c3,d9,h,h3,plusex0,pluspolar62,q3,stepO3,stepO4,stepO5,v,trivial⟩
                ·exact FQ.f20 frk17 23 ⟨A,B,C,D,F,I,U4,W,a8,b3,b8,h,h3,plusex0,pluspolar62,q,stepO3,stepO4,v,x,trivial⟩
               ·exact FQ.f17 frk4 14 ⟨bad62,c,h,n,stepO3,trivial⟩
             ·exact FQ.f23 frk29 9 ⟨A,B,C,D,F,I,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q,q3,stepO1,v,x,trivial⟩
            ·exact FQ.f22 frk31 1 ⟨A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO0,v,trivial⟩
           ·rcases oddGap64 (H) (0) with stepO0|stepO0
            ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (-1) with stepO1|stepO1
             ·exact FQ.f22 frk31 2 ⟨B.1,B.2,C,D,F,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,n,p,plusex0,pluspolar62,q,stepO1,v,x,trivial⟩
             ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (-1) with stepO2|stepO2
              ·exact FQ.f23 frk29 10 ⟨A,B.1,B.2,C,D,I,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,old62,plusex0,pluspolar62,q,stepO0,stepO2,v,trivial⟩
              ·rcases oddGap64 (i+4*P) (1) with stepO3|stepO3
               ·rcases oddGap64 (T) (-3) with stepO4|stepO4
                ·exact FQ.f21 frk18 26 ⟨B.1,B.2,C,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,plusaug20,plusex0,pluspolar62,q,stepO2,stepO3,stepO4,v,trivial⟩
                ·rcases oddGap64 (i) (0) with stepO5|stepO5
                 ·exact FQ.f19 frk8 29 ⟨B.1,B.2,F,U4,W,a8,b8,bad62,c,h,h3,old62,plusex0,stepO0,stepO5,x,trivial⟩
                 ·exact FQ.f22 frk31 3 ⟨C,D,Q9,a8,b3,b8,bad62,c,c0,d9,h3,n,old62,plusex0,pluspolar62,q,stepO0,stepO4,stepO5,v,x,xrOdd,trivial⟩
               ·exact FQ.f23 frk29 11 ⟨A,B.1,B.2,C,I,Q9,U4,W,a8,b3,b8,bad62,c,c0,h,h3,n,old62,plusex0,pluspolar62,stepO0,stepO2,stepO3,v,trivial⟩
            ·exact FQ.f24 frk27 19 ⟨A,B.1,B.2,C,F,I,U4,V,W,a8,b3,b8,bad62,c,c3,first63,h,h3,n,plusex0,q,score62,stepO0,v,trivial⟩
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·exact FQ.f24 frk27 20 ⟨A,C,D,F,I,U4,W,a8,b1,b3,b8,bad62,c,d9,e7,h,j,n,plusex0,pluspolar62,q3,stepO0,v,x,trivial⟩
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO1|stepO1
             ·exact FQ.f15 frk11 28 ⟨bad62,h,n,stepO1,trivial⟩
             ·rcases oddGap64 (R-1*g₁) (-1) with stepO2|stepO2
              ·exact FQ.f22 frk31 4 ⟨B.1,B.2,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q3,stepO0,stepO1,stepO2,v,trivial⟩
              ·rcases oddGap64 (w+uu+rB) (0) with stepO3|stepO3
               ·rcases oddGap64 (i) (0) with stepO4|stepO4
                ·rcases oddGap64 (l-2*g₁) (1) with stepO5|stepO5
                 ·rcases oddGap64 (2*a-1*o+4*R-2*g+2*yr+2*g₁) (-2) with stepO6|stepO6
                  ·exact FQ.f21 frk18 27 ⟨B.1,B.2,C,D,F,W,a8,b3,b8,bad62,c,h,h3,plusex0,pluspolar62,q,stepO2,stepO4,stepO5,stepO6,v,trivial⟩
                  ·rcases oddGap64 (w) (0) with stepO7|stepO7
                   ·rcases oddGap64 (uu-4*P+2*rB-2*exc) (1) with stepO8|stepO8
                    ·rcases oddGap64 (xr) (-2) with stepO9|stepO9
                     ·exact FQ.f22 frk31 5 ⟨B.1,B.2,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,stepO0,stepO1,stepO4,stepO7,stepO8,stepO9,v,trivial⟩
                     ·rcases oddGap64 (uu) (-1) with stepO10|stepO10
                      ·rcases oddGap64 (w+2*P) (0) with stepO11|stepO11
                       ·rcases oddGap64 (a) (1) with stepO12|stepO12
                        ·exact FQ.f22 frk31 6 ⟨B.1,B.2,C,F,U4,W,a8,b1,b3,b8,c,h,h3,j,q3,stepO0,stepO1,stepO11,stepO12,stepO4,stepO8,v,trivial⟩
                        ·rcases oddGap64 (k-4*g₁) (2) with stepO13|stepO13
                         ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (2) with stepO14|stepO14
                          ·rcases oddGap64 (s-3*g₁) (2) with stepO15|stepO15
                           ·exact FQ.f19 frk8 30 ⟨B.1,B.2,F,L,a8,b3,b8,c,plusex0,stepO1,stepO10,stepO12,stepO14,stepO15,stepO6,v,x,trivial⟩
                           ·exact FQ.f8 frk32 0 ⟨F,a8,b8,c,h,stepO13,stepO15,stepO4,trivial⟩
                          ·exact FQ.f19 frk8 31 ⟨B.1,B.2,C,F,W,a8,b3,b8,c,h3,stepO1,stepO11,stepO12,stepO14,stepO2,stepO4,stepO8,v,x,trivial⟩
                         ·exact FQ.f21 frk18 28 ⟨B.1,B.2,D,L,U4,W,a8,b3,b8,bad62,c,h3,plusex0,q,stepO1,stepO10,stepO13,stepO5,stepO6,stepO8,v,trivial⟩
                       ·exact FQ.f20 frk17 24 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c,h,h3,plusex0,stepO0,stepO1,stepO11,stepO2,stepO6,stepO7,v,trivial⟩
                      ·exact FQ.f20 frk17 25 ⟨B.1,B.2,C,D,F,U4,W,a8,b3,b8,c,h,h3,stepO0,stepO1,stepO10,stepO2,stepO4,stepO8,v,trivial⟩
                    ·exact FQ.f22 frk31 7 ⟨B.1,B.2,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,q,q3,stepO1,stepO4,stepO8,v,x,trivial⟩
                   ·exact FQ.f20 frk17 26 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,stepO1,stepO6,stepO7,v,x,trivial⟩
                 ·exact FQ.f20 frk17 27 ⟨B.1,B.2,C,D,F,W,a8,b3,b8,c,h3,n,plusex0,pluspolar62,q,stepO1,stepO2,stepO4,stepO5,v,trivial⟩
                ·exact FQ.f19 frk33 0 ⟨B.1,B.2,C,D,F,W,a8,b3,b8,c,d9,h3,plusex0,pluspolar62,q,stepO1,stepO2,stepO4,v,x,trivial⟩
               ·exact FQ.f22 frk31 8 ⟨B.1,B.2,C,D,F,U4,W,a8,b1,b3,b8,c,h,h3,j,plusex0,pluspolar62,q3,stepO1,stepO3,x,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f23 frk29 12 ⟨A,C,E,G,I,Q9,U,V,Xh,b3,bad62,c,d9,e2,h3,n,p,plusex0,pluspolar62,score62,v,x,xrOdd,trivial⟩
          ·exact FQ.f23 frk29 13 ⟨A,C,I,Q9,V,Xh,a1,b1,b3,bad62,c,d9,e2,first63,h3,j,n,old62,plusex0,pluspolar62,q3,score62,x,xrOdd,trivial⟩
          ·rcases oddGap64 (d+P) (0) with stepO0|stepO0
           ·rcases oddGap64 (s+T+g₁) (-1) with stepO1|stepO1
            ·exact FQ.f27 frk23 2 ⟨A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c3,h,h3,n,old62,plusex0,pluspolar62,score62,stepO1,v,x,trivial⟩
            ·rcases oddGap64 (k+2*i-1*m) (0) with stepO2|stepO2
             ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO3|stepO3
              ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO4|stepO4
               ·exact FQ.f15 frk11 29 ⟨bad62,h,stepO3,stepO4,trivial⟩
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
                ·exact FQ.f15 frk11 30 ⟨bad62,h,n,stepO5,trivial⟩
                ·rcases oddGap64 (i) (0) with stepO6|stepO6
                 ·exact FQ.f26 frk13 28 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,c,d9,h3,p,plusex0,pluspolar62,score62,stepO2,stepO4,stepO5,stepO6,v,x,trivial⟩
                 ·exact FQ.f24 frk27 21 ⟨C,D,E,F,G,U,a8,b3,b8,c,c3,d9,h3,old62,plusex0,pluspolar62,q,stepO2,stepO4,stepO5,stepO6,v,x,trivial⟩
              ·rcases oddGap64 (i) (0) with stepO4|stepO4
               ·exact FQ.f26 frk13 29 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO3,stepO4,v,x,trivial⟩
               ·exact FQ.f25 frk24 26 ⟨C,D,E,F,G,Q9,U,U4,a8,b3,b8,bad62,c,c3,h,h3,old62,p,plusex0,pluspolar62,q,stepO3,stepO4,v,x,trivial⟩
             ·exact FQ.f27 frk23 3 ⟨A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,c3,h3,n,old62,plusex0,pluspolar62,score62,stepO2,v,x,trivial⟩
           ·exact FQ.f26 frk13 30 ⟨C,D,E,F,G,Q9,U,U4,V,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO0,v,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f21 frk18 29 ⟨C,L,Q9,V,Xh,a7,b3,bad62,c,c3,d9,e2,first63,n,p,plusex0,pluspolar62,q,q3,score62,x,trivial⟩
         ·exact FQ.f20 frk17 28 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62,score62,x,xrOdd,trivial⟩
         ·rcases b0 with b0|b0
          ·rcases oddGap64 (z+2*R-1*T-2*g+uu-2*P) (1) with stepO0|stepO0
           ·rcases oddGap64 (o) (0) with stepO1|stepO1
            ·exact FQ.f24 frk27 22 ⟨C,F,L,Q9,U4,V,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,first63,n,plusex0,pluspolar62,q,q3,score62,stepO1,x,trivial⟩
            ·rcases oddGap64 (i) (0) with stepO2|stepO2
             ·exact FQ.f24 frk27 23 ⟨C,F,M,U4,V,W,Xh,a0,a7,a8,b0,b3,b8,bad62,c,c3,d9,n,plusex0,pluspolar62,q,q3,score62,stepO1,stepO2,trivial⟩
             ·exact FQ.f23 frk29 14 ⟨C,D,F,M,Q9,a7,a8,b0,b3,b8,bad62,c,c3,d9,h3,n,plusex0,pluspolar62,q3,stepO0,stepO2,x,xrOdd,trivial⟩
           ·exact FQ.f24 frk27 24 ⟨C,F,M,Q9,U4,V,W,a7,a8,b0,b8,bad62,c,c3,d9,e7,h3,n,plusex0,pluspolar62,q,q3,score62,stepO0,x,trivial⟩
          ·rcases v with v|v
           ·rcases B with B|B|B
            ·rcases oddGap64 (d) (-1) with stepO0|stepO0
             ·exact FQ.f24 frk27 25 ⟨A,C,D,F,I,L,M,W,a7,a8,b3,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q3,stepO0,x,trivial⟩
             ·rcases oddGap64 (d) (0) with stepO1|stepO1
              ·rcases oddGap64 (P) (0) with stepO2|stepO2
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO3|stepO3
                ·rcases oddGap64 (yr-1*uu) (0) with stepO4|stepO4
                 ·rcases oddGap64 (k-1*m) (0) with stepO5|stepO5
                  ·rcases oddGap64 (s+T+g₁) (-1) with stepO6|stepO6
                   ·exact FQ.f22 frk31 9 ⟨A,B,C,F,U4,W,a8,b0,b3,b8,bad62,h,h3,n,plusex0,pluspolar62,stepO6,v,x,trivial⟩
                   ·rcases oddGap64 (z) (0) with stepO7|stepO7
                    ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-1) with stepO8|stepO8
                     ·rcases oddGap64 (z) (-1) with stepO9|stepO9
                      ·exact FQ.f22 frk31 10 ⟨A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,stepO9,v,x,trivial⟩
                      ·rcases oddGap64 (exc) (0) with stepO10|stepO10
                       ·rcases oddGap64 (H) (0) with stepO11|stepO11
                        ·exact FQ.f24 frk27 26 ⟨A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,h,n,plusex0,pluspolar62,q,q3,stepO11,stepO7,x,trivial⟩
                        ·rcases oddGap64 (xr-1*uu) (2) with stepO12|stepO12
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO13|stepO13
                          ·exact FQ.f23 frk29 15 ⟨A,B,C,F,U4,W,b0,b1,bad62,c,h,n,plusex0,stepO11,stepO12,stepO13,stepO3,stepO7,v,x,trivial⟩
                          ·exact FQ.f23 frk29 16 ⟨A,C,F,W,a8,b0,b3,b8,bad62,c,c3,h,n,plusex0,stepO0,stepO11,stepO13,stepO2,stepO7,stepO8,v,trivial⟩
                         ·exact FQ.f13 frk9 1 ⟨F,L,a7,a8,b3,b8,c3,pluspolar62,stepO12,stepO5,trivial⟩
                       ·exact FQ.f22 frk31 11 ⟨A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,n,pluspolar62,stepO10,stepO7,v,x,trivial⟩
                     ·exact FQ.f22 frk31 12 ⟨A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,n,plusex0,q,stepO7,stepO8,v,x,trivial⟩
                    ·rcases oddGap64 (exc) (1) with stepO8|stepO8
                     ·rcases oddGap64 (exc) (0) with stepO9|stepO9
                      ·rcases oddGap64 (H) (0) with stepO10|stepO10
                       ·rcases oddGap64 (yr) (1) with stepO11|stepO11
                        ·rcases oddGap64 (w+yr+rB) (1) with stepO12|stepO12
                         ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO13|stepO13
                          ·exact FQ.f15 frk11 31 ⟨bad62,h,n,stepO13,trivial⟩
                          ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-2) with stepO14|stepO14
                           ·exact FQ.f24 frk27 27 ⟨A,B,C,F,M,W,a7,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,q3,stepO10,stepO13,stepO14,x,trivial⟩
                           ·exact FQ.f23 frk29 17 ⟨A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,c,h,h3,plusex0,q,q3,stepO10,stepO13,stepO14,x,trivial⟩
                         ·exact FQ.f22 frk31 13 ⟨A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,stepO12,x,trivial⟩
                        ·exact FQ.f22 frk31 14 ⟨A,B,C,F,M,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,stepO11,x,trivial⟩
                       ·rcases oddGap64 (2*R+xr-2*g₁-1*P) (0) with stepO11|stepO11
                        ·exact FQ.f24 frk27 28 ⟨A,C,F,W,a8,b0,b1,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,stepO0,stepO10,stepO11,stepO2,v,trivial⟩
                        ·rcases oddGap64 (l-1*xr+2*yr-1*uu-2*g₁-1*P) (-2) with stepO12|stepO12
                         ·rcases oddGap64 (a) (1) with stepO13|stepO13
                          ·rcases oddGap64 (s-3*g₁) (0) with stepO14|stepO14
                           ·rcases oddGap64 (R-1*g₁) (-1) with stepO15|stepO15
                            ·exact FQ.f21 frk18 30 ⟨A,C,L,M,a7,b0,b3,bad62,c3,d9,plusex0,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO5,stepO6,stepO7,x,trivial⟩
                            ·exact FQ.f22 frk31 15 ⟨A,C,I,L,W,a7,b3,bad62,c3,d9,plusex0,pluspolar62,q,stepO11,stepO12,stepO14,stepO15,stepO5,stepO6,stepO7,v,x,trivial⟩
                           ·exact FQ.f11 frk22 1 ⟨F,U4,W,a8,b8,c,c3,h,stepO10,stepO13,stepO14,trivial⟩
                          ·exact FQ.f24 frk27 29 ⟨A,C,D,F,L,W,a7,a8,b0,b3,b8,bad62,c,c3,h,h3,plusex0,pluspolar62,stepO0,stepO12,stepO13,stepO2,v,trivial⟩
                         ·rcases oddGap64 (s-3*g₁) (2) with stepO13|stepO13
                          ·rcases oddGap64 (l-1*o+2*z+4*R-2*g+2*yr) (-2) with stepO14|stepO14
                           ·rcases oddGap64 (R-1*g₁) (-1) with stepO15|stepO15
                            ·exact FQ.f21 frk18 31 ⟨A,C,L,M,a7,b0,b3,bad62,c3,plusex0,pluspolar62,q,stepO11,stepO12,stepO13,stepO14,stepO15,stepO5,stepO6,stepO7,x,trivial⟩
                            ·exact FQ.f22 frk31 16 ⟨A,C,I,L,W,a7,b3,bad62,c3,plusex0,pluspolar62,q,stepO11,stepO12,stepO13,stepO14,stepO15,stepO5,stepO6,stepO7,v,x,trivial⟩
                           ·exact FQ.f20 frk17 29 ⟨F,U4,W,a8,b1,b3,b8,c3,h,h3,n,q,stepO10,stepO12,stepO14,x,trivial⟩
                          ·exact FQ.f14 frk25 2 ⟨B,D,L,a7,a8,b8,c,c3,q,stepO1,stepO11,stepO13,stepO5,trivial⟩
                      ·rcases oddGap64 (2*R+uu-2*g₁-1*P) (-1) with stepO10|stepO10
                       ·rcases oddGap64 (H) (0) with stepO11|stepO11
                        ·exact FQ.f24 frk27 30 ⟨A,B,C,F,M,U4,W,a7,a8,b0,b3,b8,bad62,c,h,h3,n,pluspolar62,q,q3,stepO11,stepO9,x,trivial⟩
                        ·rcases oddGap64 (xr-1*uu) (2) with stepO12|stepO12
                         ·rcases oddGap64 (2*o+4*g-3*m) (0) with stepO13|stepO13
                          ·exact FQ.f23 frk29 18 ⟨A,B,C,F,U4,W,b0,b1,bad62,c,h,h3,n,stepO11,stepO12,stepO13,stepO3,stepO9,v,x,trivial⟩
                          ·exact FQ.f23 frk29 19 ⟨A,C,F,W,a8,b0,b3,b8,bad62,c,c3,h,h3,n,stepO0,stepO10,stepO11,stepO13,stepO2,stepO9,v,trivial⟩
                         ·exact FQ.f13 frk9 2 ⟨F,L,a7,a8,b3,b8,c3,pluspolar62,stepO12,stepO5,trivial⟩
                       ·exact FQ.f22 frk31 17 ⟨A,B,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,q,stepO10,stepO9,v,x,trivial⟩
                     ·exact FQ.f22 frk31 18 ⟨A,B,C,F,U4,W,a8,b0,b3,b8,bad62,c,h,h3,n,pluspolar62,stepO8,v,x,trivial⟩
                  ·exact FQ.f22 frk31 19 ⟨A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO5,v,x,trivial⟩
                 ·exact FQ.f22 frk31 20 ⟨A,B,D,F,I,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO4,v,x,trivial⟩
                ·exact FQ.f22 frk31 21 ⟨A,B,C,D,F,I,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO3,v,x,trivial⟩
               ·exact FQ.f24 frk27 31 ⟨A,C,D,F,I,L,M,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO2,trivial⟩
              ·exact FQ.f24 frk34 0 ⟨A,C,F,L,M,U4,W,a7,a8,b0,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q,q3,stepO1,trivial⟩
            ·rcases oddGap64 (i) (0) with stepO0|stepO0
             ·exact FQ.f22 frk31 22 ⟨A,B.1,B.2,F,I,M,U4,V,W,a7,a8,b8,bad62,c,c3,first63,h,h3,plusex0,q,q3,score62,stepO0,trivial⟩
             ·exact FQ.f20 frk17 30 ⟨B.1,B.2,F,U4,W,a7,a8,b8,bad62,c,c0,c3,h3,old62,p,plusex0,q,q3,stepO0,x,trivial⟩
            ·rcases oddGap64 (d) (-1) with stepO0|stepO0
             ·exact FQ.f23 frk29 20 ⟨B.1,B.2,C,D,F,L,M,W,a7,a8,b3,b8,bad62,c,c3,d9,h,h3,n,plusex0,pluspolar62,q3,stepO0,x,trivial⟩
             ·rcases oddGap64 (i) (0) with stepO1|stepO1
              ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO2|stepO2
               ·rcases oddGap64 (d) (0) with stepO3|stepO3
                ·rcases oddGap64 (H) (0) with stepO4|stepO4
                 ·exact FQ.f24 frk34 1 ⟨A,B.1,B.2,C,F,U4,W,a7,a8,b0,b3,b8,bad62,c,h3,h9,n,plusex0,pluspolar62,q3,stepO0,stepO1,stepO4,v,x,trivial⟩
                 ·rcases oddGap64 (P) (0) with stepO5|stepO5
                  ·rcases oddGap64 (yr-1*uu) (0) with stepO6|stepO6
                   ·rcases oddGap64 (k-1*m) (0) with stepO7|stepO7
                    ·rcases oddGap64 (R-1*g₁) (-1) with stepO8|stepO8
                     ·exact FQ.f22 frk31 23 ⟨A,B.1,B.2,C,F,W,a8,b0,b3,b8,bad62,c,h,h3,h9,n,plusex0,pluspolar62,stepO0,stepO1,stepO5,stepO8,v,trivial⟩
                     ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                      ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO10|stepO10
                       ·rcases oddGap64 (w) (0) with stepO11|stepO11
                        ·rcases oddGap64 (l-2*g₁) (0) with stepO12|stepO12
                         ·exact FQ.f21 frk35 0 ⟨B.1,B.2,C,F,L,U4,W,a8,b3,b8,bad62,h,h3,plusex0,stepO10,stepO12,stepO8,stepO9,v,x,trivial⟩
                         ·rcases oddGap64 (k-4*g₁) (2) with stepO13|stepO13
                          ·rcases oddGap64 (2*g-6*g₁-1*P) (2) with stepO14|stepO14
                           ·rcases oddGap64 (a) (1) with stepO15|stepO15
                            ·exact FQ.f16 frk7 21 ⟨C,F,U4,W,a8,b3,b8,h,n,stepO1,stepO11,stepO12,stepO15,stepO8,v,trivial⟩
                            ·exact FQ.f19 frk33 1 ⟨L,W,a7,c3,e7,h3,plusex0,q,q3,stepO10,stepO11,stepO14,stepO15,stepO2,stepO6,stepO7,stepO8,v,x,trivial⟩
                           ·exact FQ.f19 frk33 2 ⟨B.1,B.2,C,D,F,W,a7,a8,b3,b8,c3,h,n,q3,stepO1,stepO12,stepO13,stepO14,stepO8,x,trivial⟩
                          ·exact FQ.f19 frk33 3 ⟨B.1,B.2,C,D,U4,W,a8,b3,b8,h,h3,plusex0,q,stepO10,stepO11,stepO13,stepO7,stepO8,v,x,trivial⟩
                        ·exact FQ.f21 frk35 1 ⟨B.1,B.2,C,D,F,L,U4,W,a7,a8,b3,b8,c3,h,h3,plusex0,pluspolar62,q,q3,stepO10,stepO11,x,trivial⟩
                       ·exact FQ.f17 frk4 15 ⟨bad62,c,h,n,stepO10,trivial⟩
                      ·exact FQ.f20 frk17 31 ⟨B.1,B.2,C,D,F,U4,W,a8,b3,b8,c,h,h3,plusex0,pluspolar62,q,stepO8,stepO9,v,x,trivial⟩
                    ·exact FQ.f22 frk31 24 ⟨A,C,F,L,U4,W,a8,b0,b3,b8,bad62,c,h3,n,plusex0,pluspolar62,stepO7,v,x,trivial⟩
                   ·exact FQ.f21 frk35 2 ⟨B.1,B.2,D,F,L,M,U4,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO6,v,x,trivial⟩
                  ·exact FQ.f23 frk29 21 ⟨B.1,B.2,C,D,F,L,M,U4,W,a7,a8,b3,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62,q3,stepO0,stepO5,trivial⟩
                ·exact FQ.f24 frk34 2 ⟨B.1,B.2,C,D,F,L,U4,W,a7,a8,b0,b3,b8,bad62,c,c3,h3,h9,n,plusex0,pluspolar62,q,q3,stepO3,v,trivial⟩
               ·exact FQ.f21 frk35 3 ⟨B.1,B.2,C,D,F,L,M,U4,W,a8,b8,bad62,c,h,h3,n,plusex0,pluspolar62,q,stepO2,v,x,trivial⟩
              ·exact FQ.f24 frk34 3 ⟨B.1,B.2,C,D,F,M,W,a7,a8,b0,b3,b8,bad62,c,c3,d9,h3,h9,n,plusex0,pluspolar62,q3,stepO0,stepO1,x,trivial⟩
           ·rcases oddGap64 (d) (-1) with stepO0|stepO0
            ·exact FQ.f26 frk13 31 ⟨A,C,D,E,F,G,I,Q9,U,V,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62,score62,stepO0,v,x,xrOdd,trivial⟩
            ·rcases oddGap64 (d) (0) with stepO1|stepO1
             ·rcases oddGap64 (P) (0) with stepO2|stepO2
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO3|stepO3
               ·rcases oddGap64 (s+T+g₁) (-1) with stepO4|stepO4
                ·exact FQ.f27 frk23 4 ⟨A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c3,h,h3,n,old62,plusex0,pluspolar62,score62,stepO4,v,x,trivial⟩
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO5|stepO5
                 ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO6|stepO6
                  ·exact FQ.f15 frk36 0 ⟨bad62,h,stepO5,stepO6,trivial⟩
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO7|stepO7
                   ·exact FQ.f15 frk36 1 ⟨bad62,h,n,stepO7,trivial⟩
                   ·rcases oddGap64 (i) (0) with stepO8|stepO8
                    ·exact FQ.f26 frk37 0 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,c,d9,h3,p,plusex0,pluspolar62,score62,stepO3,stepO6,stepO7,stepO8,v,x,trivial⟩
                    ·exact FQ.f24 frk34 4 ⟨C,D,E,F,G,U,a8,b3,b8,c,c3,d9,h3,old62,plusex0,pluspolar62,q,stepO3,stepO6,stepO7,stepO8,v,x,trivial⟩
                 ·rcases oddGap64 (i) (0) with stepO6|stepO6
                  ·exact FQ.f26 frk37 1 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b3,b8,bad62,c,d9,h,h3,p,plusex0,pluspolar62,score62,stepO5,stepO6,v,x,trivial⟩
                  ·exact FQ.f23 frk29 22 ⟨C,D,E,F,G,Q9,U,a8,b3,b8,c,h3,p,plusex0,pluspolar62,q,stepO3,stepO5,stepO6,v,x,xrOdd,trivial⟩
               ·exact FQ.f27 frk23 5 ⟨A,C,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,c3,h3,n,old62,plusex0,pluspolar62,score62,stepO0,stepO3,v,x,trivial⟩
              ·exact FQ.f26 frk37 2 ⟨A,C,D,E,F,G,I,Q9,U,U4,V,W,a8,b3,b8,bad62,c,h,h3,n,plusex0,pluspolar62,score62,stepO0,stepO2,v,trivial⟩
             ·exact FQ.f26 frk37 3 ⟨C,D,E,F,G,Q9,U,U4,V,a8,b3,b8,bad62,c,c3,h,h3,n,old62,p,plusex0,pluspolar62,q,score62,stepO1,v,trivial⟩
       ·rcases q3 with q3|q3
        ·rcases v with v|v
         ·rcases c with c|c|c
          ·exact FQ.f23 frk29 23 ⟨C,D,L,Q9,U4,a5,a8,b1,b3,b8,bad62,c,d9,h,n,old62,plusex0,pluspolar62,q3,v,x,xrOdd,trivial⟩
          ·exact FQ.f26 frk37 4 ⟨A,C,D,I,L,Q9,U4,V,Xh,a1,a5,a8,b1,b3,b8,bad62,c,c0,d9,e2,n,old62,plusex0,q3,v,x,xrOdd,trivial⟩
          ·rcases oddGap64 (R-1*g₁) (0) with stepO0|stepO0
           ·exact FQ.f23 frk29 24 ⟨C,D,L,M,U4,a0,a8,b1,b3,b8,bad62,c,d9,h,j,n,p,plusex0,pluspolar62,q,q3,stepO0,xrOdd,trivial⟩
           ·rcases oddGap64 (d-1*o-1*z+2*i-3*R+8*H+4*T+w-3*g+6*m-4*xr+3*yr+4*g₁+2*P+exc) (-1) with stepO1|stepO1
            ·rcases oddGap64 (4*g-3*m+4*P) (-1) with stepO2|stepO2
             ·exact FQ.f23 frk29 25 ⟨C,D,L,U4,a7,a8,b3,b8,bad62,c,d9,j,n,plusex0,pluspolar62,q,q3,stepO0,stepO1,stepO2,v,x,trivial⟩
             ·rcases oddGap64 (4*R+2*uu-4*g₁+P-3*rB) (-1) with stepO3|stepO3
              ·exact FQ.f23 frk29 26 ⟨C,D,L,U4,a0,a8,b1,b3,b8,bad62,c,d9,j,n,p,plusex0,pluspolar62,q3,stepO0,stepO2,stepO3,v,x,trivial⟩
              ·rcases oddGap64 (w) (-1) with stepO4|stepO4
               ·exact FQ.f23 frk29 27 ⟨C,D,L,U4,W,a7,a8,b3,b8,bad62,c,d9,h3,j,n,p,plusex0,q,q3,stepO0,stepO1,stepO4,v,trivial⟩
               ·exact FQ.f23 frk29 28 ⟨C,D,L,a7,a8,b3,b8,bad62,c,d9,h3,n,p,plusex0,q,stepO1,stepO2,stepO3,stepO4,v,x,xrOdd,trivial⟩
            ·exact FQ.f19 frk33 4 ⟨b1,bad62,c,h,n,stepO1,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f24 frk34 5 ⟨C,D,E,G,L,Q9,U,U4,a5,a8,b3,b8,bad62,c,d9,n,p,plusex0,pluspolar62,v,x,xrOdd,trivial⟩
          ·exact FQ.f21 frk35 4 ⟨A,D,I,L,M,Q9,U4,V,Xh,a1,a5,b1,bad62,c,c0,d9,e2,old62,plusex0,q3,x,xrOdd,trivial⟩
          ·rcases oddGap64 (l) (0) with stepO0|stepO0
           ·exact FQ.f23 frk29 29 ⟨D,E,G,L,Q9,U,U4,a5,a8,b8,bad62,c,d9,h,n,p,plusex0,q,stepO0,v,x,xrOdd,trivial⟩
           ·exact FQ.f24 frk34 6 ⟨C,D,E,G,L,U,U4,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62,q,stepO0,v,x,xrOdd,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f23 frk29 30 ⟨C,D,L,M,Q9,U4,a5,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,x,xrOdd,trivial⟩
         ·exact FQ.f23 frk29 31 ⟨C,D,L,Q9,U4,V,a1,a5,a8,b3,b8,bad62,c,c0,c1,d9,first63,n,p,plusex0,pluspolar62,q,x,xrOdd,trivial⟩
         ·rcases oddGap64 (k-1*m) (-1) with stepO0|stepO0
          ·exact FQ.f23 frk38 0 ⟨C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO0,x,xrOdd,trivial⟩
          ·rcases oddGap64 (e-4*m+π₀) (-1) with stepO1|stepO1
           ·exact FQ.f23 frk38 1 ⟨C,D,L,M,U4,a0,a7,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,x,xrOdd,trivial⟩
           ·rcases oddGap64 (d) (0) with stepO2|stepO2
            ·rcases oddGap64 (i) (0) with stepO3|stepO3
             ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO4|stepO4
              ·exact FQ.f23 frk38 2 ⟨C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,p,plusex0,pluspolar62,q,q3,stepO1,stepO4,x,xrOdd,trivial⟩
              ·rcases oddGap64 (d) (-1) with stepO5|stepO5
               ·exact FQ.f24 frk34 7 ⟨A,C,D,I,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,e7,h,n,plusex0,pluspolar62,q3,stepO5,x,xrOdd,trivial⟩
               ·rcases oddGap64 (P) (0) with stepO6|stepO6
                ·rcases oddGap64 (yr-1*uu) (0) with stepO7|stepO7
                 ·rcases oddGap64 (k-1*m) (0) with stepO8|stepO8
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO9|stepO9
                   ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO10|stepO10
                    ·exact FQ.f21 frk35 5 ⟨C,D,M,U4,a0,a7,a8,b3,b8,c3,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO10,stepO8,x,xrOdd,trivial⟩
                    ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO11|stepO11
                     ·exact FQ.f15 frk36 2 ⟨bad62,h,n,stepO11,trivial⟩
                     ·rcases oddGap64 (xr-1*uu) (1) with stepO12|stepO12
                      ·rcases oddGap64 (R-1*g₁) (0) with stepO13|stepO13
                       ·exact FQ.f20 frk39 0 ⟨C,D,M,U4,a0,a8,b3,b8,c,d9,p,plusex0,pluspolar62,q,stepO1,stepO11,stepO13,stepO8,x,xrOdd,trivial⟩
                       ·exact FQ.f21 frk35 6 ⟨A,C,D,I,M,W,a8,b3,b8,c,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO11,stepO12,stepO13,x,trivial⟩
                      ·exact FQ.f17 frk4 16 ⟨D,U4,a0,a7,a8,b3,b8,c3,d9,pluspolar62,stepO1,stepO12,stepO2,stepO8,xrOdd,trivial⟩
                   ·exact FQ.f22 frk31 25 ⟨C,D,M,U4,a0,a7,a8,b3,b8,c,c3,d9,p,plusex0,pluspolar62,q,q3,stepO1,stepO8,stepO9,x,xrOdd,trivial⟩
                  ·exact FQ.f23 frk38 3 ⟨C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO8,x,xrOdd,trivial⟩
                 ·exact FQ.f23 frk38 4 ⟨D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO7,x,xrOdd,trivial⟩
                ·exact FQ.f23 frk38 5 ⟨C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q3,stepO1,stepO2,stepO6,xrOdd,trivial⟩
             ·exact FQ.f23 frk38 6 ⟨C,D,M,U4,a0,a7,a8,b3,b8,bad62,c,c3,d9,n,p,plusex0,pluspolar62,q,q3,stepO0,stepO3,x,xrOdd,trivial⟩
            ·exact FQ.f23 frk38 7 ⟨C,D,F,M,U4,a7,a8,b3,b8,bad62,c,c3,d9,h,n,p,plusex0,pluspolar62,q,q3,stepO1,stepO2,xrOdd,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk39 1 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 22 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases U4 with U4|U4
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (4*s-5*a+o+z-8*i+4*b-8*R-2*w+4*g-5*m-4*yr-2*P) (-1) with stepO1|stepO1
          ·exact FQ.f24 frk34 8 ⟨A,C,D,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,h,h3,n,plusex0,q,stepO1,x,trivial⟩
          ·rcases oddGap64 (a-1*d+2*i-4*b+3*R+w-1*g+m+yr-1*exc) (0) with stepO2|stepO2
           ·exact FQ.f16 frk7 23 ⟨bad62,first63,h,stepO0,stepO2,trivial⟩
           ·exact FQ.f23 frk38 8 ⟨A,C,D,E,F,G,I,U4,V,W,a8,b8,c,d9,h,h3,plusex0,q,stepO1,stepO2,x,trivial⟩
         ·exact FQ.f24 frk34 9 ⟨A,C,D,E,F,G,I,U4,V,W,a8,b8,bad62,c,d9,first63,h,h3,plusex0,q,stepO0,x,trivial⟩
        ·exact FQ.f22 frk31 26 ⟨C,D,E,G,L,M,Q9,U4,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,q,x,xrOdd,trivial⟩
  ·rcases c0 with c0|c0
   ·rcases C with C|C
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·exact FQ.f21 frk35 7 ⟨C,F,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,trivial⟩
       ·exact FQ.f22 frk31 27 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62.1,pluspolar62.2,x,trivial⟩
       ·exact FQ.f23 frk38 9 ⟨C,F,Q9,U4,V,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f21 frk35 8 ⟨C,F,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
       ·exact FQ.f20 frk39 2 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
       ·rcases b0 with b0|b0
        ·exact FQ.f22 frk31 28 ⟨C,F,M,Q9,V,a8,b0,b3,b8,bad62,c,c0,d9,e7,first63,h3,n,plusex0,pluspolar62.1,pluspolar62.2,score62,xrOdd,trivial⟩
        ·rcases v with v|v
         ·rcases q3 with q3|q3
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (H) (0) with stepO2|stepO2
             ·rcases oddGap64 (uu) (-1) with stepO3|stepO3
              ·exact FQ.f10 frk19 1 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO3,trivial⟩
              ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO4|stepO4
               ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO5|stepO5
                ·rcases oddGap64 (T+m-1*uu) (-1) with stepO6|stepO6
                 ·exact FQ.f22 frk31 29 ⟨A,C,F,I,a8,b1,b3,b8,c0,d9,h,j,p,plusex0,q3,stepO5,stepO6,v,trivial⟩
                 ·exact FQ.f20 frk39 3 ⟨A,C,I,L,b1,c0,d9,h,j,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO3,stepO5,stepO6,v,trivial⟩
                ·exact FQ.f17 frk4 17 ⟨bad62,c,h,n,stepO5,trivial⟩
               ·exact FQ.f23 frk38 10 ⟨A,C,F,I,L,a8,b1,b8,c,c0,d9,h,j,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO3,stepO4,v,trivial⟩
             ·exact FQ.f24 frk34 10 ⟨A,C,F,I,L,a8,b1,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO2,v,trivial⟩
            ·exact FQ.f23 frk38 11 ⟨A,F,I,L,a8,b1,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO1,v,trivial⟩
           ·exact FQ.f24 frk34 11 ⟨A,C,F,I,L,a8,b1,b8,bad62,c,c0,d9,h,j,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO0,v,trivial⟩
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
             ·exact FQ.f10 frk19 2 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO2,trivial⟩
             ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
              ·exact FQ.f22 frk31 30 ⟨A,C,F,U4,W,a0,a8,b0,b8,bad62,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,v,trivial⟩
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO4|stepO4
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO6|stepO6
                 ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO7|stepO7
                  ·exact FQ.f15 frk36 3 ⟨bad62,h,stepO6,stepO7,trivial⟩
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO8|stepO8
                   ·exact FQ.f15 frk36 4 ⟨bad62,h,n,stepO8,trivial⟩
                   ·rcases oddGap64 (a+d-1*o+R-1*g+2*g₁) (0) with stepO9|stepO9
                    ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO10|stepO10
                     ·exact FQ.f10 frk19 3 ⟨A,b0,e7,h9,plusaug20,pluspolar62.1,pluspolar62.2,stepO10,stepO9,trivial⟩
                     ·rcases oddGap64 (o) (-1) with stepO11|stepO11
                      ·exact FQ.f15 frk36 5 ⟨A,I,W,a0,a7,c0,c3,d9,p,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO11,stepO4,trivial⟩
                      ·rcases oddGap64 (2*o+i+y) (1) with stepO12|stepO12
                       ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (1) with stepO13|stepO13
                        ·rcases oddGap64 (z+3*i+4*R-4*g+2*m+y) (-1) with stepO14|stepO14
                         ·exact FQ.f21 frk35 9 ⟨A,C,U4,W,a0,a7,b0,c,c0,plusex0,pluspolar62.1,pluspolar62.2,stepO13,stepO14,stepO2,stepO4,stepO8,v,trivial⟩
                         ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (-1) with stepO15|stepO15
                          ·exact FQ.f22 frk31 31 ⟨C,U4,W,a0,a7,b0,c,c0,plusex0,pluspolar62.1,pluspolar62.2,stepO13,stepO14,stepO15,stepO2,stepO4,stepO7,stepO8,v,trivial⟩
                          ·rcases oddGap64 (2*l+3*z+i+8*R-4*g+4*yr+y) (0) with stepO16|stepO16
                           ·rcases oddGap64 (s-3*g₁) (-1) with stepO17|stepO17
                            ·exact FQ.f17 frk4 18 ⟨U4,W,a0,b3,e7,h,h9,pluspolar62.1,pluspolar62.2,stepO0,stepO11,stepO16,stepO17,stepO3,stepO7,stepO9,trivial⟩
                            ·rcases oddGap64 (2*z+2*i-1*m+4*g₁+2*rB) (4) with stepO18|stepO18
                             ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO19|stepO19
                              ·rcases oddGap64 (i+4*R-4*g+y+8*g₁) (-1) with stepO20|stepO20
                               ·rcases oddGap64 (i+4*R-4*g+y+8*g₁) (-2) with stepO21|stepO21
                                ·exact FQ.f16 frk7 24 ⟨A,U4,W,a7,b3,c0,p,stepO13,stepO14,stepO18,stepO21,stepO4,trivial⟩
                                ·rcases oddGap64 (d) (-1) with stepO22|stepO22
                                 ·exact FQ.f2 frk40 0 ⟨e7,stepO11,stepO22,trivial⟩
                                 ·exact FQ.f18 frk10 13 ⟨U4,W,a7,h9,pluspolar62.1,pluspolar62.2,stepO11,stepO13,stepO16,stepO19,stepO21,stepO22,stepO5,stepO7,stepO9,trivial⟩
                               ·exact FQ.f16 frk7 25 ⟨U4,W,c,h,h9,pluspolar62.1,pluspolar62.2,stepO11,stepO16,stepO17,stepO19,stepO2,stepO20,stepO5,stepO7,trivial⟩
                              ·exact FQ.f11 frk22 2 ⟨a0,b3,n,stepO12,stepO15,stepO19,trivial⟩
                             ·exact FQ.f16 frk7 26 ⟨A,W,a7,b3,c,d9,h9,stepO11,stepO13,stepO14,stepO17,stepO18,stepO2,stepO4,trivial⟩
                           ·exact FQ.f18 frk10 14 ⟨U4,W,a0,a7,b3,d9,e7,n,pluspolar62.1,pluspolar62.2,stepO13,stepO16,stepO4,stepO9,trivial⟩
                        ·exact FQ.f17 frk4 19 ⟨W,a0,b1,c0,c3,d9,h,p,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO12,stepO13,stepO5,trivial⟩
                       ·exact FQ.f21 frk35 10 ⟨C,W,a7,b0,c,c0,c3,d9,h3,h9,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO12,stepO2,stepO4,stepO5,stepO8,v,trivial⟩
                    ·exact FQ.f20 frk39 4 ⟨A,C,F,W,a0,a8,b0,b8,c,d9,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO5,stepO8,stepO9,v,trivial⟩
                 ·rcases oddGap64 (z+3*i+4*R-4*g+2*m+y) (0) with stepO7|stepO7
                  ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO8|stepO8
                   ·exact FQ.f20 frk39 5 ⟨A,C,F,W,a0,a8,b0,b3,b8,c,d9,e7,h9,plusaug20,plusex0,stepO2,stepO6,stepO8,v,trivial⟩
                   ·rcases oddGap64 (i) (0) with stepO9|stepO9
                    ·exact FQ.f19 frk33 5 ⟨A,C,U4,W,b0,c,c0,d9,h,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO5,stepO6,stepO9,v,trivial⟩
                    ·exact FQ.f15 frk36 6 ⟨A,W,a0,a7,c0,c3,d9,p,q3,stepO4,stepO7,stepO8,stepO9,trivial⟩
                  ·exact FQ.f20 frk39 6 ⟨C,F,W,a0,a8,b0,b8,c,c0,d9,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO5,stepO6,stepO7,v,trivial⟩
                ·exact FQ.f10 frk19 4 ⟨F,L,a8,b8,pluspolar62.1,pluspolar62.2,stepO0,stepO5,trivial⟩
               ·exact FQ.f22 frk41 0 ⟨A,C,F,U4,W,a0,a8,b0,b3,b8,bad62,c,c0,d9,n,p,plusex0,stepO2,stepO4,v,trivial⟩
            ·exact FQ.f21 frk35 11 ⟨A,F,M,U4,W,a0,a8,b0,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,trivial⟩
           ·exact FQ.f22 frk41 1 ⟨A,C,F,M,U4,W,a0,a8,b0,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO0,trivial⟩
         ·rcases oddGap64 (uu) (0) with stepO0|stepO0
          ·rcases oddGap64 (yr) (0) with stepO1|stepO1
           ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
            ·exact FQ.f10 frk19 5 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO2,trivial⟩
            ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO3|stepO3
             ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (-1) with stepO4|stepO4
              ·exact FQ.f25 frk24 27 ⟨A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,c3,first63,h,h3,n,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,stepO4,v,x,trivial⟩
              ·rcases oddGap64 (H) (0) with stepO5|stepO5
               ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO6|stepO6
                ·exact FQ.f15 frk36 7 ⟨bad62,h,n,stepO6,trivial⟩
                ·rcases oddGap64 (6*s+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-4*P) (1) with stepO7|stepO7
                 ·rcases oddGap64 (11*z+21*i+20*R+4*H+12*T+4*w-12*g+14*m+12*yr+y+12*g₁+8*P) (-2) with stepO8|stepO8
                  ·rcases oddGap64 (T+4*g₁-2*P) (-2) with stepO9|stepO9
                   ·exact FQ.f25 frk24 28 ⟨A,C,E,F,G,I,U,a8,b0,b8,bad62,c0,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,stepO4,stepO5,stepO7,stepO8,stepO9,v,trivial⟩
                   ·rcases oddGap64 (z+i+2*R-2*g+y+4*g₁-2*P) (0) with stepO10|stepO10
                    ·rcases oddGap64 (6*a-1*d-1*o+10*i+10*R+2*H+6*T+2*w-6*g+7*m+6*yr+6*g₁+3*P) (-2) with stepO11|stepO11
                     ·exact FQ.f25 frk24 29 ⟨A,C,E,G,U,U4,V,W,b0,bad62,c0,d9,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO2,stepO3,stepO5,stepO7,stepO9,v,x,trivial⟩
                     ·rcases oddGap64 (6*s+d+o-6*z-10*i-10*R-2*H-2*w+6*g-7*m-6*yr-3*P) (0) with stepO12|stepO12
                      ·exact FQ.f25 frk24 30 ⟨A,C,E,G,U,U4,V,W,b0,bad62,c0,first63,h,h3,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO12,stepO2,stepO3,stepO5,stepO6,stepO8,stepO9,v,x,trivial⟩
                      ·rcases oddGap64 (2*o-2*z-2*i-4*R+m+2*y-4*P) (1) with stepO13|stepO13
                       ·exact FQ.f25 frk24 31 ⟨A,C,E,G,U,U4,V,W,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO13,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x,trivial⟩
                       ·rcases oddGap64 (o-1*z+yy-1*R+g-1*zz) (-1) with stepO14|stepO14
                        ·exact FQ.f25 frk42 0 ⟨A,C,G,U,U4,V,W,b0,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO14,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x,trivial⟩
                        ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (0) with stepO15|stepO15
                         ·rcases oddGap64 (z+3*i+4*R-1*m-1*y+4*P) (-2) with stepO16|stepO16
                          ·rcases oddGap64 (zz-2*g₁+P) (0) with stepO17|stepO17
                           ·rcases oddGap64 (5*d-1*o-3*z-2*i-5*R-4*H-1*w+3*g-2*m-3*yr+3*exc) (-2) with stepO18|stepO18
                            ·exact FQ.f25 frk42 1 ⟨A,C,E,G,U,U4,V,W,b0,bad62,first63,h,h3,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO18,stepO2,stepO3,stepO4,stepO5,stepO7,stepO8,stepO9,v,x,trivial⟩
                            ·rcases oddGap64 (l+2*a-1*o+4*R-2*g+2*yr) (-1) with stepO19|stepO19
                             ·exact FQ.f19 frk33 6 ⟨A,bad62,h,stepO11,stepO18,stepO19,stepO7,stepO8,x,trivial⟩
                             ·exact FQ.f19 frk33 7 ⟨A,bad62,old62,stepO11,stepO18,stepO19,stepO7,stepO8,x,trivial⟩
                           ·exact FQ.f24 frk34 12 ⟨A,C,U,U4,V,W,b0,bad62,c0,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO17,stepO2,stepO3,stepO5,stepO7,stepO8,stepO9,v,x,trivial⟩
                          ·exact FQ.f21 frk35 12 ⟨C,E,G,L,U,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO13,stepO15,stepO16,stepO2,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8,stepO9,v,trivial⟩
                         ·exact FQ.f25 frk42 2 ⟨C,G,U,U4,V,W,b0,bad62,first63,h,h3,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO11,stepO14,stepO15,stepO2,stepO3,stepO4,stepO5,stepO6,stepO7,stepO8,stepO9,v,trivial⟩
                    ·exact FQ.f25 frk42 3 ⟨A,C,E,G,I,U,U4,V,W,b0,bad62,d9,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO2,stepO3,stepO5,stepO7,stepO8,v,x,trivial⟩
                  ·exact FQ.f25 frk42 4 ⟨A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,d9,first63,h,h3,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,stepO5,stepO6,stepO8,v,x,trivial⟩
                 ·exact FQ.f25 frk42 5 ⟨A,C,E,G,I,U,U4,V,W,b0,bad62,c,c0,first63,h,h3,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,stepO4,stepO5,stepO7,v,x,trivial⟩
               ·exact FQ.f25 frk42 6 ⟨A,C,E,G,I,U,U4,V,W,b0,bad62,c,c3,d9,first63,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,score62,stepO2,stepO3,stepO5,v,x,trivial⟩
             ·exact FQ.f10 frk19 6 ⟨F,L,a8,b8,pluspolar62.1,pluspolar62.2,stepO0,stepO3,trivial⟩
           ·exact FQ.f26 frk37 5 ⟨A,E,F,G,I,U,U4,V,W,a8,b0,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO1,v,x,trivial⟩
          ·exact FQ.f27 frk23 6 ⟨A,C,E,F,G,I,U,U4,V,W,a8,b0,b8,bad62,c,c0,c3,d9,first63,h,h3,n,old62,plusex0,pluspolar62.1,pluspolar62.2,stepO0,v,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f22 frk41 2 ⟨C,F,L,U4,V,a0,a8,b3,b8,bad62,c,c0,d9,e2,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·exact FQ.f18 frk10 15 ⟨L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·rcases b0 with b0|b0
       ·exact FQ.f22 frk41 3 ⟨C,F,L,U4,V,a0,a8,b0,b3,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,xrOdd,trivial⟩
       ·exact FQ.f22 frk41 4 ⟨A,C,F,L,M,U4,a0,a8,b0,b3,b8,bad62,c,c0,d9,n,p,plusex0,pluspolar62.1,pluspolar62.2,xrOdd,trivial⟩
    ·rcases U4 with U4|U4
     ·rcases Q9 with Q9|Q9
      ·rcases c with c|c|c
       ·exact FQ.f20 frk39 7 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
       ·exact FQ.f22 frk41 5 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
       ·exact FQ.f25 frk42 7 ⟨A,C,E,F,G,I,Q9,U4,V,W,a0,a8,b8,bad62,c,c0,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk39 8 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f16 frk7 27 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
       ·rcases oddGap64 (o) (0) with stepO0|stepO0
        ·rcases oddGap64 (z+i-2*yy+2*R-2*g+2*zz+y) (-1) with stepO1|stepO1
         ·exact FQ.f24 frk34 13 ⟨A,C,E,F,G,I,U4,V,W,a8,b8,bad62,c,c0,first63,h,n,plusex0,pluspolar62.1,pluspolar62.2,q,stepO0,stepO1,x,trivial⟩
         ·rcases oddGap64 (2*l+4*s-1*a-1*o+z-8*i+4*b-2*w-5*m-2*P) (0) with stepO2|stepO2
          ·rcases oddGap64 (2*o+i+y) (1) with stepO3|stepO3
           ·rcases oddGap64 (d-1*o+z+R-1*g+2*g₁) (0) with stepO4|stepO4
            ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO5|stepO5
             ·exact FQ.f15 frk36 8 ⟨bad62,h,n,stepO5,trivial⟩
             ·rcases oddGap64 (i) (0) with stepO6|stepO6
              ·exact FQ.f24 frk34 14 ⟨C,E,F,G,I,U4,V,W,a8,b8,bad62,c,first63,h,h3,plusex0,stepO1,stepO5,stepO6,x,trivial⟩
              ·exact FQ.f23 frk38 12 ⟨C,E,F,G,I,V,a8,b8,bad62,c,c0,d9,first63,h,h3,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO5,stepO6,x,trivial⟩
            ·exact FQ.f23 frk38 13 ⟨C,F,G,I,L,V,a8,b8,bad62,c,d9,first63,h,n,plusex0,pluspolar62.1,pluspolar62.2,q,stepO1,stepO4,x,trivial⟩
           ·exact FQ.f23 frk38 14 ⟨C,E,F,G,I,V,a8,b8,bad62,c,c0,first63,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q,stepO0,stepO3,x,trivial⟩
          ·exact FQ.f24 frk34 15 ⟨C,E,F,G,I,U4,V,W,a8,b8,bad62,c,c0,d9,first63,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO2,x,trivial⟩
        ·exact FQ.f23 frk38 15 ⟨C,E,F,G,M,U4,V,W,a8,b8,bad62,c,c0,c1,first63,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO0,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f20 frk39 9 ⟨A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd,trivial⟩
      ·exact FQ.f18 frk10 16 ⟨L,U4,V,Xh,a0,a1,bad62,c,c0,c1,d9,e2,first63,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
      ·exact FQ.f24 frk34 16 ⟨A,C,E,F,G,I,L,U4,V,a0,a8,b8,bad62,c,c0,d9,first63,n,p,plusex0,pluspolar62.1,pluspolar62.2,x,xrOdd,trivial⟩
   ·rcases D with D|D
    ·rcases Q9 with Q9|Q9
     ·rcases c with c|c|c
      ·exact FQ.f16 frk7 28 ⟨D,L,Q9,V,W,Xh,a0,bad62,c,d9,e2,first63,h,plusex0,pluspolar62.1,pluspolar62.2,q,trivial⟩
      ·exact FQ.f17 frk4 20 ⟨Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,d9,e2,first63,h,old62,plusex0,trivial⟩
      ·rcases C with C|C
       ·rcases oddGap64 (i) (0) with stepO0|stepO0
        ·exact FQ.f22 frk41 6 ⟨C,D,F,Q9,V,W,a0,a8,b3,b8,bad62,c,c0,d9,first63,n,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO0,trivial⟩
        ·exact FQ.f22 frk41 7 ⟨C,D,F,M,Q9,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,q,stepO0,trivial⟩
       ·exact FQ.f24 frk34 17 ⟨C,D,E,F,G,Q9,V,W,a0,a5,a8,b8,bad62,c,c0,c1,c3,d9,e2,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f16 frk7 29 ⟨D,L,Q9,V,Xh,bad62,c,d9,e2,first63,h,plusex0,pluspolar62.1,pluspolar62.2,q,x,xrOdd,trivial⟩
      ·exact FQ.f16 frk7 30 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
      ·rcases oddGap64 (z) (0) with stepO0|stepO0
       ·exact FQ.f20 frk39 10 ⟨D,F,Q9,V,Xh,a8,b8,bad62,c,c0,c1,d9,e7,first63,plusex0,pluspolar62.1,pluspolar62.2,q,score62,stepO0,xrOdd,trivial⟩
       ·exact FQ.f20 frk39 11 ⟨D,F,Q9,V,Xh,a8,b8,bad62,c,c0,c1,d9,e7,first63,h,plusex0,pluspolar62.1,pluspolar62.2,q,stepO0,xrOdd,trivial⟩
    ·rcases C with C|C
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·exact FQ.f21 frk35 13 ⟨C,F,M,Q9,V,W,a0,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,trivial⟩
        ·exact FQ.f22 frk41 8 ⟨C,F,Q9,V,W,a0,a1,a8,b3,b8,bad62,c,c1,e2,first63,h,n,plusex0,pluspolar62.1,pluspolar62.2,x,trivial⟩
        ·exact FQ.f23 frk38 16 ⟨C,F,M,Q9,U4,V,W,a0,a8,b3,b8,bad62,c,c0,c3,d9,first63,h,n,old62,plusex0,pluspolar62.1,pluspolar62.2,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f21 frk35 14 ⟨C,F,M,Q9,V,a8,b3,b8,bad62,c,d9,e2,first63,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
        ·exact FQ.f20 frk39 12 ⟨C,Q9,V,Xh,a1,b3,bad62,c,c1,d9,first63,h,h3,n,p,plusex0,pluspolar62.1,pluspolar62.2,score62,x,xrOdd,trivial⟩
        ·rcases b0 with b0|b0
         ·exact FQ.f22 frk41 9 ⟨C,F,M,Q9,U4,V,a8,b0,b3,b8,bad62,c,d9,e7,first63,h3,n,plusex0,pluspolar62.1,pluspolar62.2,score62,xrOdd,trivial⟩
         ·rcases q3 with q3|q3
          ·rcases oddGap64 (R-1*g₁+P) (0) with stepO0|stepO0
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-2) with stepO2|stepO2
             ·exact FQ.f22 frk41 10 ⟨A,C,D,F,I,M,U4,a8,b1,b3,b8,d9,h,h3,j,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO2,trivial⟩
             ·rcases oddGap64 (uu) (0) with stepO3|stepO3
              ·rcases oddGap64 (yr) (0) with stepO4|stepO4
               ·rcases oddGap64 (H) (0) with stepO5|stepO5
                ·rcases oddGap64 (uu) (-1) with stepO6|stepO6
                 ·exact FQ.f10 frk19 7 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO6,trivial⟩
                 ·rcases oddGap64 (w) (-1) with stepO7|stepO7
                  ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO8|stepO8
                   ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO9|stepO9
                    ·rcases oddGap64 (o+z-1*i+e-1*m+4*g₁) (0) with stepO10|stepO10
                     ·rcases oddGap64 (a) (1) with stepO11|stepO11
                      ·rcases oddGap64 (g-3*g₁+P) (1) with stepO12|stepO12
                       ·exact FQ.f22 frk41 11 ⟨A,C,D,I,M,a8,b1,b8,d9,h,j,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO12,stepO6,stepO8,stepO9,xrOdd,trivial⟩
                       ·exact FQ.f13 frk9 3 ⟨D,a8,b3,b8,p,pluspolar62.1,pluspolar62.2,stepO0,stepO11,stepO12,stepO3,trivial⟩
                      ·exact FQ.f22 frk41 12 ⟨A,C,D,I,M,U4,a8,b1,b8,h,h3,j,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO11,stepO6,stepO8,stepO9,xrOdd,trivial⟩
                     ·exact FQ.f22 frk41 13 ⟨A,C,D,I,M,U4,a8,b1,b8,d9,h,h3,j,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO6,stepO8,stepO9,xrOdd,trivial⟩
                    ·exact FQ.f17 frk4 21 ⟨bad62,c,h,n,stepO9,trivial⟩
                   ·exact FQ.f10 frk19 8 ⟨F,L,a8,b8,pluspolar62.1,pluspolar62.2,stepO3,stepO8,trivial⟩
                  ·exact FQ.f24 frk34 18 ⟨A,C,D,F,I,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO6,stepO7,xrOdd,trivial⟩
                ·exact FQ.f24 frk34 19 ⟨A,C,D,F,I,M,a8,b1,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO0,stepO5,xrOdd,trivial⟩
               ·exact FQ.f23 frk38 17 ⟨A,D,F,I,M,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO4,xrOdd,trivial⟩
              ·exact FQ.f24 frk34 20 ⟨A,C,D,F,I,M,U4,a8,b1,b8,bad62,c,d9,h,h3,j,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO3,xrOdd,trivial⟩
            ·exact FQ.f23 frk38 18 ⟨A,C,D,F,I,M,U4,a8,b1,b3,b8,c,d9,h,h3,j,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO1,trivial⟩
           ·exact FQ.f22 frk41 14 ⟨A,C,D,F,I,M,U4,W,a8,b3,b8,bad62,c,d9,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,stepO0,trivial⟩
          ·rcases oddGap64 (uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (yr) (0) with stepO1|stepO1
            ·rcases oddGap64 (uu) (-1) with stepO2|stepO2
             ·exact FQ.f10 frk19 9 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO2,trivial⟩
             ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
              ·exact FQ.f21 frk35 15 ⟨A,C,D,M,a8,b0,b8,bad62,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,trivial⟩
              ·rcases oddGap64 (k+2*i-1*m) (0) with stepO4|stepO4
               ·rcases oddGap64 (a-1*o+2*R-1*T-2*g+uu) (0) with stepO5|stepO5
                ·rcases oddGap64 (R-1*g₁+P) (-2) with stepO6|stepO6
                 ·rcases oddGap64 (d) (-1) with stepO7|stepO7
                  ·exact FQ.f21 frk35 16 ⟨A,C,F,M,a0,a8,b0,b3,b8,bad62,c,d9,e7,h,n,plusaug20,plusex0,stepO2,stepO6,stepO7,trivial⟩
                  ·exact FQ.f21 frk35 17 ⟨A,C,F,M,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusaug20,plusex0,stepO2,stepO6,stepO7,trivial⟩
                 ·rcases oddGap64 (d) (-1) with stepO7|stepO7
                  ·exact FQ.f19 frk33 8 ⟨A,D,I,W,a0,a7,a8,b3,b8,c3,d9,e7,pluspolar62.1,pluspolar62.2,q3,stepO0,stepO4,stepO6,stepO7,trivial⟩
                  ·rcases oddGap64 (d) (0) with stepO8|stepO8
                   ·rcases oddGap64 (i+H) (0) with stepO9|stepO9
                    ·exact FQ.f22 frk41 15 ⟨A,C,M,U4,W,a7,b0,bad62,c,d9,h,h9,j,n,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO2,stepO5,stepO7,stepO9,trivial⟩
                    ·rcases oddGap64 (R-1*g₁+P) (-1) with stepO10|stepO10
                     ·rcases oddGap64 (i+y) (0) with stepO11|stepO11
                      ·exact FQ.f20 frk39 13 ⟨A,C,M,U4,W,b0,bad62,c,d9,h,h9,n,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO11,stepO2,stepO5,stepO7,trivial⟩
                      ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (1) with stepO12|stepO12
                       ·exact FQ.f21 frk35 18 ⟨A,C,M,a7,b0,b3,bad62,c,d9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO11,stepO12,stepO2,stepO4,stepO7,trivial⟩
                       ·rcases oddGap64 (2*o-1*z+i+y) (0) with stepO13|stepO13
                        ·exact FQ.f19 frk33 9 ⟨D,W,a8,b1,b8,c3,d9,h,h3,pluspolar62.1,pluspolar62.2,q3,stepO0,stepO12,stepO13,stepO5,stepO6,stepO8,trivial⟩
                        ·rcases oddGap64 (z-1*i-1*y) (-1) with stepO14|stepO14
                         ·rcases oddGap64 (4*H-2*T-4*g+m-2*xr+2*uu+y) (2) with stepO15|stepO15
                          ·rcases oddGap64 (i) (0) with stepO16|stepO16
                           ·exact FQ.f21 frk35 19 ⟨A,C,M,b0,b1,bad62,c,h,n,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO11,stepO12,stepO14,stepO16,stepO2,stepO5,stepO7,trivial⟩
                           ·rcases oddGap64 (g-3*g₁+P) (-1) with stepO17|stepO17
                            ·exact FQ.f16 frk7 31 ⟨W,a0,a7,b3,c3,d9,pluspolar62.1,pluspolar62.2,q3,stepO11,stepO15,stepO16,stepO17,stepO4,stepO6,trivial⟩
                            ·exact FQ.f17 frk4 22 ⟨D,W,a7,a8,b3,b8,c3,p,pluspolar62.1,pluspolar62.2,q3,stepO0,stepO16,stepO17,stepO4,stepO6,stepO8,trivial⟩
                          ·exact FQ.f22 frk41 16 ⟨A,C,M,W,b0,b1,bad62,c,c3,h,n,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO11,stepO14,stepO15,stepO2,stepO5,stepO7,trivial⟩
                         ·exact FQ.f22 frk41 17 ⟨A,C,M,W,a7,b0,bad62,c,c3,h,n,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO11,stepO13,stepO14,stepO2,stepO5,stepO7,trivial⟩
                     ·exact FQ.f24 frk34 21 ⟨A,C,D,I,M,U4,W,a7,a8,b8,bad62,c,c3,h,h3,n,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO10,stepO2,stepO5,stepO7,trivial⟩
                   ·exact FQ.f22 frk41 18 ⟨A,C,M,U4,W,a7,b0,bad62,c,c3,h,h3,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,q3,stepO2,stepO5,stepO8,trivial⟩
                ·exact FQ.f10 frk19 10 ⟨F,L,a8,b8,pluspolar62.1,pluspolar62.2,stepO0,stepO5,trivial⟩
               ·exact FQ.f21 frk35 20 ⟨A,C,D,M,a8,b0,b8,bad62,c,d9,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO4,trivial⟩
            ·exact FQ.f20 frk39 14 ⟨A,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,trivial⟩
           ·exact FQ.f21 frk35 21 ⟨A,C,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO0,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f22 frk41 19 ⟨C,D,L,U4,V,a0,a5,a8,b3,b8,bad62,c,d9,first63,h,n,plusex0,pluspolar62.1,pluspolar62.2,q,x,xrOdd,trivial⟩
       ·exact FQ.f18 frk10 17 ⟨D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd,trivial⟩
       ·rcases b0 with b0|b0
        ·rcases v with v|v
         ·rcases Q9 with Q9|Q9
          ·rcases oddGap64 (2*d-2*R+T+2*g-1*uu) (0) with stepO0|stepO0
           ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO1|stepO1
            ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+4*T+w-3*g+4*m+3*yr+4*g₁+2*P+exc) (-1) with stepO2|stepO2
             ·rcases oddGap64 (s-1*e-1*m+uu+g₁) (-1) with stepO3|stepO3
              ·exact FQ.f21 frk35 22 ⟨C,Q9,W,a0,a8,b3,b8,bad62,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,v,trivial⟩
              ·rcases oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-3) with stepO4|stepO4
               ·exact FQ.f20 frk39 15 ⟨C,Q9,W,a0,a8,b8,c0,d9,h,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO2,stepO3,stepO4,v,trivial⟩
               ·rcases oddGap64 (o-2*R+T+2*g-1*uu) (-1) with stepO5|stepO5
                ·exact FQ.f19 frk33 10 ⟨C,F,L,M,Q9,W,a0,a8,b8,c0,d9,h,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO5,trivial⟩
                ·rcases oddGap64 (yr+rB) (0) with stepO6|stepO6
                 ·exact FQ.f12 frk43 0 ⟨C,F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO6,xrOdd,trivial⟩
                 ·rcases oddGap64 (uu+rB) (0) with stepO7|stepO7
                  ·exact FQ.f11 frk22 3 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO7,xrOdd,trivial⟩
                  ·rcases oddGap64 (4*s-1*π₀+4*uu+4*g₁) (0) with stepO8|stepO8
                   ·exact FQ.f21 frk35 23 ⟨F,Q9,W,a0,a8,bad62,c0,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO3,stepO5,stepO6,stepO7,stepO8,v,trivial⟩
                   ·rcases oddGap64 (4*e+4*m-1*π₀) (0) with stepO9|stepO9
                    ·exact FQ.f20 frk39 16 ⟨F,Q9,W,a0,a8,b8,c0,h,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO2,stepO5,stepO6,stepO8,stepO9,v,trivial⟩
                    ·rcases oddGap64 (8*s-7*o+2*z-12*i+6*R-8*T-2*w-10*g-8*m-6*yr+8*uu-4*P-2*exc) (2) with stepO10|stepO10
                     ·rcases oddGap64 (7*o-2*z+12*i-6*R+16*T+2*w+10*g+8*m+6*yr-8*uu+8*g₁+4*P+2*exc) (-3) with stepO11|stepO11
                      ·exact FQ.f20 frk39 17 ⟨C,M,Q9,W,a0,a8,b8,c0,h,p,plusaug20,plusex0,stepO10,stepO11,stepO2,stepO5,stepO8,stepO9,trivial⟩
                      ·rcases oddGap64 (d+3*o-1*z+6*i-3*R+4*T+w+5*g+4*m-1*π₀+3*yr+4*g₁+2*P+exc) (0) with stepO12|stepO12
                       ·rcases oddGap64 (T+m-1*uu) (-1) with stepO13|stepO13
                        ·rcases oddGap64 (o-1*z-2*R+T+2*g-1*uu) (0) with stepO14|stepO14
                         ·rcases oddGap64 (8*R+T+2*w-4*g+12*e+8*m-2*π₀+6*yr+7*uu+8*g₁+4*P+2*exc) (0) with stepO15|stepO15
                          ·rcases oddGap64 (s-1*m+uu+g₁) (1) with stepO16|stepO16
                           ·rcases oddGap64 (4*a+d-1*o-1*z+6*i+5*R+w-3*g+3*yr+4*uu+4*g₁+2*P+exc) (3) with stepO17|stepO17
                            ·rcases oddGap64 (7*o-2*z+12*i-6*R+8*T+2*w+10*g-8*e+6*yr+8*g₁+4*P+2*exc) (-2) with stepO18|stepO18
                             ·rcases oddGap64 (5*z+12*i+8*R+T+2*w-4*g+6*yr+7*uu+8*g₁+4*P+2*exc) (6) with stepO19|stepO19
                              ·rcases oddGap64 (4*e+4*m-1*π₀) (1) with stepO20|stepO20
                               ·rcases oddGap64 (w) (-1) with stepO21|stepO21
                                ·rcases oddGap64 (exc) (0) with stepO22|stepO22
                                 ·rcases oddGap64 (l+o+2*T+2*g+2*yr-2*uu) (-1) with stepO23|stepO23
                                  ·exact FQ.f21 frk35 24 ⟨C,Q9,W,a0,a8,b8,bad62,c0,h,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO10,stepO15,stepO17,stepO18,stepO23,stepO9,v,trivial⟩
                                  ·rcases oddGap64 (4*T+π₀) (-1) with stepO24|stepO24
                                   ·rcases oddGap64 (k+2*e-1*m) (0) with stepO25|stepO25
                                    ·rcases oddGap64 (o-1*m+3*yr+4*uu+2*P+exc) (0) with stepO26|stepO26
                                     ·rcases oddGap64 (z-1*i-1*R+g-1*P-1*rB) (-2) with stepO27|stepO27
                                      ·exact FQ.f18 frk10 18 ⟨W,a0,b8,plusaug20,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO12,stepO2,stepO26,stepO27,stepO5,stepO6,stepO8,trivial⟩
                                      ·exact FQ.f16 frk44 0 ⟨Q9,h,stepO0,stepO11,stepO14,stepO19,stepO27,trivial⟩
                                     ·exact FQ.f17 frk4 23 ⟨M,a8,c0,d9,stepO0,stepO11,stepO13,stepO15,stepO18,stepO2,stepO26,stepO9,trivial⟩
                                    ·exact FQ.f20 frk39 18 ⟨a8,bad62,n,stepO1,stepO11,stepO13,stepO18,stepO20,stepO25,trivial⟩
                                   ·exact FQ.f20 frk39 19 ⟨C,M,Q9,W,a0,a8,c0,h,p,plusex0,stepO1,stepO15,stepO18,stepO19,stepO2,stepO24,stepO8,stepO9,trivial⟩
                                 ·exact FQ.f20 frk39 20 ⟨Q9,W,a0,a8,b8,c0,h,p,stepO1,stepO15,stepO18,stepO19,stepO2,stepO22,stepO6,stepO8,stepO9,v,trivial⟩
                                ·exact FQ.f20 frk39 21 ⟨Q9,W,a0,a8,b8,c0,h,p,plusex0,stepO1,stepO15,stepO18,stepO19,stepO2,stepO21,stepO6,stepO8,stepO9,trivial⟩
                               ·exact FQ.f20 frk39 22 ⟨C,Q9,W,b8,c0,h,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO12,stepO14,stepO15,stepO19,stepO2,stepO20,stepO3,stepO4,v,trivial⟩
                              ·exact FQ.f20 frk39 23 ⟨C,Q9,W,a8,b8,c0,d9,h,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO15,stepO17,stepO18,stepO19,stepO6,stepO8,v,trivial⟩
                             ·exact FQ.f20 frk39 24 ⟨F,Q9,W,b8,c0,h,plusaug20,plusex0,stepO1,stepO12,stepO14,stepO15,stepO18,stepO2,stepO6,stepO8,stepO9,v,trivial⟩
                            ·exact FQ.f19 frk33 11 ⟨C,M,Q9,W,a8,b8,c0,h,plusaug20,plusex0,stepO11,stepO12,stepO14,stepO15,stepO17,stepO2,stepO9,trivial⟩
                           ·exact FQ.f20 frk39 25 ⟨C,M,Q9,W,a8,b8,c0,h,plusaug20,plusex0,stepO1,stepO10,stepO12,stepO14,stepO15,stepO16,stepO2,stepO9,trivial⟩
                          ·exact FQ.f20 frk39 26 ⟨C,M,Q9,W,a8,b8,c0,d9,h,plusex0,stepO1,stepO12,stepO13,stepO15,stepO2,stepO3,stepO4,stepO5,trivial⟩
                         ·exact FQ.f20 frk39 27 ⟨Q9,W,a0,a8,b8,c0,h,plusaug20,plusex0,stepO0,stepO1,stepO12,stepO14,stepO2,stepO6,stepO8,stepO9,v,trivial⟩
                        ·exact FQ.f20 frk39 28 ⟨Q9,W,a0,b8,c0,h,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO13,stepO2,stepO5,stepO6,stepO8,stepO9,v,trivial⟩
                       ·exact FQ.f19 frk33 12 ⟨C,F,M,Q9,W,a0,b3,b8,c0,h,p,plusaug20,plusex0,pluspolar62.1,pluspolar62.2,stepO12,stepO2,stepO5,trivial⟩
                     ·exact FQ.f20 frk39 29 ⟨C,M,Q9,W,a0,a8,b8,c0,h,p,plusaug20,plusex0,stepO1,stepO10,stepO2,stepO4,stepO5,stepO9,trivial⟩
             ·exact FQ.f17 frk4 24 ⟨bad62,c,h,n,stepO2,trivial⟩
            ·exact FQ.f20 frk39 30 ⟨C,F,Q9,W,a0,a8,b3,b8,c,c0,d9,h,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,v,trivial⟩
           ·exact FQ.f21 frk35 25 ⟨C,F,Q9,W,a0,a8,b3,b8,bad62,c,c0,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO0,v,trivial⟩
          ·rcases oddGap64 (4*d+2*i-4*H+2*T+4*g-1*m+2*xr-2*uu) (-2) with stepO0|stepO0
           ·rcases oddGap64 (2*o-4*H+2*T+4*g+2*e-1*m+2*xr-2*uu) (-1) with stepO1|stepO1
            ·exact FQ.f23 frk38 19 ⟨C,F,L,M,Q9,a8,b0,b1,b8,bad62,c,c0,d9,e7,h,n,plusex0,pluspolar62.1,pluspolar62.2,stepO1,xrOdd,trivial⟩
            ·rcases oddGap64 (4*H-4*g+2*e+m-2*xr+4*P) (1) with stepO2|stepO2
             ·exact FQ.f23 frk38 20 ⟨C,F,L,Q9,a7,a8,b0,b8,bad62,c,c0,d9,e7,n,plusex0,pluspolar62.1,pluspolar62.2,stepO0,stepO2,v,xrOdd,trivial⟩
             ·rcases oddGap64 (4*k-1*π₀) (-1) with stepO3|stepO3
              ·exact FQ.f23 frk38 21 ⟨C,Q9,a8,b0,b1,b8,bad62,c,c0,d9,e7,h3,n,plusex0,pluspolar62.1,pluspolar62.2,stepO0,stepO2,stepO3,v,xrOdd,trivial⟩
              ·rcases oddGap64 (3*s+m-1*π₀+3*uu+3*g₁) (0) with stepO4|stepO4
               ·rcases oddGap64 (uu) (-1) with stepO5|stepO5
                ·exact FQ.f10 frk19 11 ⟨F,L,a8,b3,b8,pluspolar62.1,pluspolar62.2,stepO5,trivial⟩
                ·exact FQ.f23 frk38 22 ⟨C,Q9,a8,b1,b3,bad62,c0,d9,h,h3,n,plusex0,stepO1,stepO2,stepO4,stepO5,v,trivial⟩
               ·exact FQ.f23 frk38 23 ⟨C,L,M,Q9,a7,a8,b0,b8,bad62,c,c0,d9,e7,h,n,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO4,xrOdd,trivial⟩
           ·exact FQ.f23 frk38 24 ⟨C,F,L,Q9,a7,a8,b0,b3,b8,bad62,c,c0,d9,h3,n,plusex0,pluspolar62.1,pluspolar62.2,stepO0,v,xrOdd,trivial⟩
         ·exact FQ.f25 frk42 8 ⟨C,D,E,G,U,U4,V,a0,a8,b0,b3,b8,bad62,c,c0,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,q,score62,v,xrOdd,trivial⟩
        ·rcases oddGap64 (i) (0) with stepO0|stepO0
         ·rcases oddGap64 (yr-1*uu) (0) with stepO1|stepO1
          ·rcases oddGap64 (k-1*m) (0) with stepO2|stepO2
           ·rcases oddGap64 (s+T+g₁) (-1) with stepO3|stepO3
            ·exact FQ.f22 frk41 20 ⟨A,C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO3,xrOdd,trivial⟩
            ·rcases oddGap64 (T+m-1*uu) (-1) with stepO4|stepO4
             ·exact FQ.f22 frk41 21 ⟨A,C,D,M,U4,a0,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO0,stepO4,xrOdd,trivial⟩
             ·rcases oddGap64 (yr) (-1) with stepO5|stepO5
              ·rcases oddGap64 (d) (3) with stepO6|stepO6
               ·rcases oddGap64 (R-1*g₁+P) (2) with stepO7|stepO7
                ·exact FQ.f18 frk10 19 ⟨C,D,U4,a0,a8,b0,b3,b8,d9,h9,p,pluspolar62.1,pluspolar62.2,stepO2,stepO5,stepO7,xrOdd,trivial⟩
                ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO8|stepO8
                 ·exact FQ.f15 frk36 9 ⟨bad62,h,n,stepO8,trivial⟩
                 ·exact FQ.f21 frk35 26 ⟨C,D,L,M,U4,a0,a8,b0,b3,b8,c,d9,h9,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,stepO7,stepO8,xrOdd,trivial⟩
               ·exact FQ.f22 frk41 22 ⟨C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO6,xrOdd,trivial⟩
              ·rcases oddGap64 (yr) (0) with stepO6|stepO6
               ·rcases oddGap64 (e) (0) with stepO7|stepO7
                ·exact FQ.f21 frk35 27 ⟨D,L,M,U4,a0,b0,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,stepO4,stepO5,stepO7,xrOdd,trivial⟩
                ·rcases oddGap64 (rB) (1) with stepO8|stepO8
                 ·rcases oddGap64 (a+2*d-1*i+e-1*m+4*g₁) (0) with stepO9|stepO9
                  ·rcases oddGap64 (y) (1) with stepO10|stepO10
                   ·rcases oddGap64 (y) (0) with stepO11|stepO11
                    ·rcases oddGap64 (w) (0) with stepO12|stepO12
                     ·rcases oddGap64 (w) (-1) with stepO13|stepO13
                      ·rcases oddGap64 (exc) (1) with stepO14|stepO14
                       ·rcases oddGap64 (exc) (0) with stepO15|stepO15
                        ·rcases oddGap64 (d) (1) with stepO16|stepO16
                         ·rcases oddGap64 (R-1*g₁+P) (1) with stepO17|stepO17
                          ·rcases oddGap64 (d) (0) with stepO18|stepO18
                           ·exact FQ.f16 frk44 1 ⟨C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62.1,pluspolar62.2,stepO18,stepO2,stepO6,xrOdd,trivial⟩
                           ·rcases oddGap64 (g-3*g₁+P) (2) with stepO19|stepO19
                            ·exact FQ.f11 frk22 4 ⟨b0,h9,p,pluspolar62.1,pluspolar62.2,stepO0,stepO17,stepO18,stepO19,stepO7,stepO9,trivial⟩
                            ·exact FQ.f16 frk44 2 ⟨C,D,L,U4,a8,b3,b8,p,pluspolar62.1,pluspolar62.2,stepO16,stepO17,stepO19,stepO2,stepO6,xrOdd,trivial⟩
                          ·exact FQ.f20 frk39 31 ⟨C,D,L,M,a8,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO16,stepO17,stepO5,trivial⟩
                         ·rcases oddGap64 (g-3*g₁+P) (5) with stepO17|stepO17
                          ·exact FQ.f20 frk45 0 ⟨D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO16,stepO17,stepO5,stepO7,trivial⟩
                          ·exact FQ.f22 frk41 23 ⟨C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO17,stepO6,xrOdd,trivial⟩
                        ·rcases oddGap64 (d) (0) with stepO16|stepO16
                         ·exact FQ.f16 frk44 3 ⟨C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62.1,pluspolar62.2,stepO16,stepO2,stepO6,xrOdd,trivial⟩
                         ·rcases oddGap64 (g-3*g₁+P) (2) with stepO17|stepO17
                          ·exact FQ.f20 frk45 1 ⟨D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,pluspolar62.1,pluspolar62.2,stepO15,stepO16,stepO17,stepO5,stepO7,trivial⟩
                          ·exact FQ.f22 frk41 24 ⟨C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62.1,pluspolar62.2,stepO15,stepO17,stepO6,xrOdd,trivial⟩
                       ·exact FQ.f22 frk41 25 ⟨C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62.1,pluspolar62.2,stepO14,stepO6,xrOdd,trivial⟩
                      ·rcases oddGap64 (exc) (0) with stepO14|stepO14
                       ·rcases oddGap64 (d) (0) with stepO15|stepO15
                        ·exact FQ.f16 frk44 4 ⟨C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62.1,pluspolar62.2,stepO15,stepO2,stepO6,xrOdd,trivial⟩
                        ·rcases oddGap64 (g-3*g₁+P) (2) with stepO16|stepO16
                         ·exact FQ.f20 frk45 2 ⟨D,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO13,stepO15,stepO16,stepO5,stepO7,trivial⟩
                         ·exact FQ.f22 frk41 26 ⟨C,D,L,U4,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO13,stepO16,stepO6,xrOdd,trivial⟩
                       ·exact FQ.f22 frk41 27 ⟨C,D,L,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,pluspolar62.1,pluspolar62.2,stepO13,stepO14,stepO6,xrOdd,trivial⟩
                     ·exact FQ.f22 frk41 28 ⟨C,D,L,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO12,stepO6,xrOdd,trivial⟩
                    ·rcases oddGap64 (w) (-1) with stepO12|stepO12
                     ·rcases oddGap64 (exc) (0) with stepO13|stepO13
                      ·rcases oddGap64 (d) (0) with stepO14|stepO14
                       ·exact FQ.f16 frk44 5 ⟨C,D,L,U4,a0,a8,b3,b8,d9,pluspolar62.1,pluspolar62.2,stepO14,stepO2,stepO6,xrOdd,trivial⟩
                       ·rcases oddGap64 (R-1*g₁+P) (1) with stepO15|stepO15
                        ·exact FQ.f11 frk22 5 ⟨U4,b0,p,stepO0,stepO11,stepO14,stepO15,stepO2,xrOdd,trivial⟩
                        ·exact FQ.f22 frk41 29 ⟨C,D,L,M,U4,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO15,stepO5,xrOdd,trivial⟩
                      ·exact FQ.f22 frk41 30 ⟨C,D,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,pluspolar62.1,pluspolar62.2,stepO11,stepO13,stepO2,stepO6,xrOdd,trivial⟩
                     ·exact FQ.f22 frk41 31 ⟨C,D,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO11,stepO12,stepO2,stepO6,xrOdd,trivial⟩
                   ·exact FQ.f22 frk46 0 ⟨C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO10,stepO6,xrOdd,trivial⟩
                  ·exact FQ.f22 frk46 1 ⟨C,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO6,stepO9,xrOdd,trivial⟩
                 ·exact FQ.f22 frk46 2 ⟨C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO6,stepO8,trivial⟩
               ·exact FQ.f20 frk45 3 ⟨A,D,M,a8,b0,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO6,trivial⟩
           ·exact FQ.f22 frk46 3 ⟨A,C,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO2,xrOdd,trivial⟩
          ·exact FQ.f22 frk46 4 ⟨A,D,L,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO1,xrOdd,trivial⟩
         ·exact FQ.f22 frk46 5 ⟨A,C,D,M,U4,a0,a8,b0,b3,b8,bad62,c,d9,h,h9,n,p,plusex0,pluspolar62.1,pluspolar62.2,stepO0,xrOdd,trivial⟩
     ·rcases U4 with U4|U4
      ·rcases Q9 with Q9|Q9
       ·rcases c with c|c|c
        ·exact FQ.f20 frk45 4 ⟨A,C,E,G,I,L,Q9,V,W,a0,bad62,c,d9,e2,first63,h,n,plusex0,trivial⟩
        ·exact FQ.f22 frk46 6 ⟨A,C,E,G,I,Q9,V,W,Xh,a0,a1,bad62,c,c1,c3,e2,first63,h,n,old62,plusex0,x,trivial⟩
        ·exact FQ.f24 frk34 22 ⟨C,D,E,F,G,Q9,U4,V,W,a0,a8,b8,bad62,c,c3,d9,e2,first63,h,n,old62,plusex0,x,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk45 5 ⟨A,C,E,G,I,L,Q9,V,bad62,c,d9,e2,first63,h,n,plusex0,x,xrOdd,trivial⟩
        ·exact FQ.f16 frk44 6 ⟨Q9,V,Xh,a1,bad62,c,c1,e2,first63,h,h3,p,plusex0,x,xrOdd,trivial⟩
        ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (1) with stepO0|stepO0
         ·rcases oddGap64 (b) (0) with stepO1|stepO1
          ·rcases oddGap64 (yy) (0) with stepO2|stepO2
           ·rcases oddGap64 (exc) (0) with stepO3|stepO3
            ·rcases oddGap64 (i-1*e) (-1) with stepO4|stepO4
             ·exact FQ.f24 frk34 23 ⟨A,C,E,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO4,x,trivial⟩
             ·rcases oddGap64 (d+P) (0) with stepO5|stepO5
              ·rcases oddGap64 (yr-1*zz) (0) with stepO6|stepO6
               ·rcases oddGap64 (s+T+g₁) (-1) with stepO7|stepO7
                ·exact FQ.f24 frk34 24 ⟨A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c0,d9,first63,h,h3,n,p,plusex0,stepO7,x,trivial⟩
                ·rcases oddGap64 (k+2*i-1*m) (0) with stepO8|stepO8
                 ·rcases oddGap64 (a-1*o-1*yy+R-1*g+zz) (0) with stepO9|stepO9
                  ·rcases oddGap64 (4*s-4*a-1*d+o+z-6*i-5*R-1*w+3*g-4*m-3*yr-2*P-1*exc) (0) with stepO10|stepO10
                   ·exact FQ.f15 frk36 10 ⟨bad62,h,n,stepO10,trivial⟩
                   ·rcases oddGap64 (5*a-1*o-1*z+8*i-4*b+8*R+4*T+2*w-4*g+5*m+4*yr+4*g₁+2*P) (-1) with stepO11|stepO11
                    ·exact FQ.f18 frk10 20 ⟨bad62,first63,h,stepO0,stepO11,stepO7,trivial⟩
                    ·rcases oddGap64 (T) (-3) with stepO12|stepO12
                     ·rcases oddGap64 (i) (0) with stepO13|stepO13
                      ·exact FQ.f23 frk38 25 ⟨A,C,E,F,G,I,M,U4,V,W,a8,b8,c,c0,h,h3,plusex0,q,stepO10,stepO11,stepO12,stepO13,x,trivial⟩
                      ·exact FQ.f20 frk45 6 ⟨A,C,E,F,G,I,M,a8,b8,c,c0,d9,h3,p,plusex0,stepO10,stepO12,stepO13,x,trivial⟩
                     ·exact FQ.f23 frk38 26 ⟨A,C,E,F,G,I,U4,V,W,a5,a8,b8,c,d9,h,h3,plusex0,stepO10,stepO11,stepO12,x,trivial⟩
                  ·exact FQ.f24 frk34 25 ⟨A,C,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO9,x,trivial⟩
                 ·exact FQ.f15 frk36 11 ⟨bad62,n,stepO0,stepO8,trivial⟩
               ·exact FQ.f24 frk34 26 ⟨A,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO6,x,trivial⟩
              ·exact FQ.f24 frk34 27 ⟨A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO5,trivial⟩
            ·exact FQ.f24 frk34 28 ⟨A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,stepO3,x,trivial⟩
           ·exact FQ.f24 frk34 29 ⟨A,C,E,F,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO2,x,trivial⟩
          ·exact FQ.f24 frk34 30 ⟨A,C,E,F,G,I,M,U4,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,n,p,plusex0,stepO1,x,trivial⟩
         ·exact FQ.f24 frk34 31 ⟨A,C,E,F,G,I,M,U4,V,W,a5,a8,b8,bad62,c,c0,d9,first63,h,h3,p,plusex0,stepO0,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk45 7 ⟨A,C,E,G,I,L,U4,V,a0,a5,bad62,c,d9,first63,n,plusex0,x,xrOdd,trivial⟩
       ·exact FQ.f18 frk10 21 ⟨D,L,U4,V,Xh,a0,a1,a5,bad62,c,c0,c1,d9,first63,p,plusex0,q,x,xrOdd,trivial⟩
       ·exact FQ.f22 frk46 7 ⟨C,D,E,G,L,M,U4,a0,a5,a8,b8,bad62,c,c0,d9,h,n,p,plusex0,q,x,xrOdd,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
