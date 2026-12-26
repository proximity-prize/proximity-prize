import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def fz1:FQC.R:=.le (.neg (.v 1)) (.v 0)
private noncomputable def fz2:FQC.R:=.lt (.sub (.sub (.neg (.sub (.v 2) (.add (.v 3) (.mul 2 (.v 4))))) (.v 0)) (.v 5)) (.mul 2 (.v 1))
private noncomputable def fz3:FQC.R:=.eq (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 2)) (.v 0)) (.v 5)) (.mul 2 (.v 1))
private noncomputable def fz4:FQC.R:=.lt (.mul 2 (.v 1)) (.sub (.sub (.neg (.sub (.v 2) (.add (.v 3) (.mul 2 (.v 4))))) (.v 0)) (.v 5))
private noncomputable def fz5:FQC.R:=.lt (.mul 2 (.v 7)) (.sub (.sub (.add (.add (.mul 2 (.v 5)) (.v 4)) (.v 6)) (.v 2)) (.v 0))
private noncomputable def fz6:FQC.R:=.eq (.mul 2 (.v 1)) (.sub (.sub (.neg (.v 5)) (.v 0)) (.v 4))
private noncomputable def fz7:FQC.R:=.eq (.add (.v 2) (.mul 2 (.v 3))) (.add (.add (.v 5) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fz8:FQC.R:=.le (.v 9) (.v 8)
private noncomputable def fz9:FQC.R:=.le (.sub (.sub (.sub (.v 3) (.v 0)) (.v 1)) (.v 9)) (.v 7)
private noncomputable def fz10:FQC.R:=.lt (.mul 2 (.v 8)) (.sub (.add (.add (.add (.mul 2 (.v 5)) (.v 2)) (.v 6)) (.v 0)) (.v 4))
private noncomputable def fz11:FQC.R:=.eq (.add (.v 2) (.mul 2 (.v 3))) (.add (.add (.v 5) (.mul 2 (.v 7))) (.v 6))
private noncomputable def fz12:FQC.R:=.le (.v 9) (.v 7)
private noncomputable def fz13:FQC.R:=.le (.sub (.sub (.sub (.add (.v 2) (.v 3)) (.v 4)) (.v 1)) (.v 9)) (.v 8)
private noncomputable def fz14:FQC.R:=.lt (.sub (.mul 2 (.v 0)) (.add (.v 1) (.mul 2 (.v 2)))) (.k 0)
private noncomputable def fz15:FQC.R:=.lt (.add (.v 1) (.mul 2 (.v 2))) (.v 0)
private noncomputable def fz16:FQC.R:=.le (.k 0) (.v 0)
private noncomputable def fz17:FQC.R:=.lt (.mul 2 (.v 8)) (.add (.sub (.add (.add (.add (.mul 2 (.v 5)) (.v 2)) (.v 6)) (.v 0)) (.v 4)) (.k 2))
private noncomputable def fz18:FQC.R:=.le (.v 9) (.sub (.v 7) (.k 1))
private noncomputable def fz19:FQC.R:=.lt (.mul 2 (.v 7)) (.add (.sub (.sub (.add (.add (.mul 2 (.v 5)) (.v 4)) (.v 6)) (.v 2)) (.v 0)) (.k 2))
private noncomputable def fz20:FQC.R:=.le (.v 9) (.sub (.v 8) (.k 1))
private noncomputable def fz21:FQC.R:=.lt (.add (.add (.add (.add (.mul 5 (.v 8)) (.mul 2 (.v 5))) (.mul 6 (.v 9))) (.mul 22 (.v 0))) (.v 4)) (.add (.add (.mul 5 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fz22:FQC.R:=.le (.add (.add (.mul 5 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.add (.add (.add (.add (.mul 2 (.v 5)) (.mul 6 (.v 9))) (.mul 2 (.v 0))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 10)) (.v 1))))
private noncomputable def fz23:FQC.R:=.le (.v 6) (.add (.sub (.mul 2 (.v 1)) (.add (.v 2) (.mul 2 (.v 3)))) (.mul 2 (.v 0)))
private noncomputable def fz24:FQC.R:=.le (.sub (.mul 2 (.v 10)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fz25:FQC.R:=.lt (.mul 4 (.v 2)) (.sub (.add (.mul 2 (.v 1)) (.v 0)) (.k 3))
private noncomputable def fz26:FQC.R:=.le (.add (.v 3) (.v 4)) (.v 2)
private noncomputable def fz27:FQC.R:=.le (.sub (.v 0) (.k 1)) (.mul 2 (.v 3))
private noncomputable def fz28:FQC.R:=.le (.sub (.sub (.v 1) (.v 3)) (.k 1)) (.mul 2 (.v 4))
private noncomputable def fz29:FQC.R:=.lt (.mul 4 (.v 6)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.v 4)) (.v 0)) (.v 2)) (.k 3))
private noncomputable def fz30:FQC.R:=.le (.sub (.add (.mul 2 (.v 5)) (.v 1)) (.k 3)) (.mul 4 (.v 6))
private noncomputable def fz31:FQC.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 4)) (.v 0)) (.v 2)) (.mul 2 (.v 5))
private noncomputable def fz32:FQC.R:=.lt (.k 0) (.v 4)
private noncomputable def fz33:FQC.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.v 4)) (.v 0)) (.v 2)) (.k 3))
private noncomputable def fz34:FQC.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 1)) (.v 0)) (.mul 2 (.v 5))
private noncomputable def fz35:FQC.R:=.lt (.add (.add (.add (.add (.v 5) (.mul 6 (.v 7))) (.v 0)) (.v 2)) (.mul 4 (.v 4))) (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fz36:FQC.R:=.le (.neg (.v 0)) (.v 1)
private noncomputable def fz37:FQC.R:=.le (.v 6) (.k 1)
private noncomputable def fz38:FQC.R:=.eq (.v 4) (.k 1)
private noncomputable def fz39:FQC.R:=.lt (.v 4) (.k 0)
private noncomputable def fz40:FQC.R:=.lt (.mul 2 (.sub (.v 4) (.v 1))) (.sub (.v 0) (.v 2))
private noncomputable def fz41:FQC.R:=.eq (.add (.v 0) (.mul 2 (.v 1))) (.add (.add (.v 2) (.mul 2 (.v 4))) (.v 3))
private noncomputable def fz42:FQC.R:=.eq (.v 3) (.k 0)
private noncomputable def fz43:FQC.R:=.lt (.sub (.v 0) (.v 2)) (.mul 2 (.sub (.v 4) (.v 1)))
private noncomputable def fz44:FQC.R:=.lt (.mul 2 (.sub (.sub (.neg (.v 1)) (.v 3)) (.v 0))) (.sub (.v 2) (.add (.v 3) (.v 0)))
private noncomputable def fz45:FQC.R:=.eq (.mul 2 (.v 1)) (.sub (.sub (.neg (.v 3)) (.v 0)) (.v 2))
private noncomputable def fz46:FQC.R:=.lt (.sub (.v 2) (.add (.v 3) (.v 0))) (.mul 2 (.sub (.sub (.neg (.v 1)) (.v 3)) (.v 0)))
private noncomputable def fz47:FQC.R:=.lt (.add (.mul 2 (.v 1)) (.v 2)) (.v 0)
private noncomputable def fz48:FQC.R:=.eq (.v 0) (.add (.mul 2 (.v 1)) (.v 3))
private noncomputable def fz49:FQC.R:=.eq (.v 2) (.v 3)
private noncomputable def fz50:FQC.R:=.lt (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def fz51:FQC.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.v 0)
private noncomputable def fz52:FQC.R:=.eq (.sub (.v 0) (.v 1)) (.add (.mul 2 (.v 2)) (.v 3))
private noncomputable def fz53:FQC.R:=.lt (.v 0) (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fz54:FQC.R:=.le (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 6)) (.add (.add (.add (.v 5) (.mul 6 (.v 7))) (.v 0)) (.v 2))
private noncomputable def fz55:FQC.R:=.eq (.v 4) (.k 0)
private noncomputable def fz56:FQC.R:=.lt (.add (.add (.mul 2 (.v 2)) (.k 1)) (.v 1)) (.v 3)
private noncomputable def fz57:FQC.R:=.eq (.add (.v 3) (.v 0)) (.add (.mul 2 (.v 2)) (.v 4))
private noncomputable def fz58:FQC.R:=.le (.v 4) (.k 1)
private noncomputable def fz59:FQC.R:=.lt (.mul 2 (.add (.add (.v 6) (.mul 2 (.v 9))) (.v 10))) (.add (.sub (.sub (.add (.mul 2 (.add (.mul 2 (.v 7)) (.v 8))) (.add (.mul 2 (.v 11)) (.v 5))) (.add (.mul 2 (.v 6)) (.v 8))) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def fz60:FQC.R:=.ge (.mul 2 (.v 4)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def fz61:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 6)) (.v 8))
private noncomputable def fz62:FQC.R:=.eq (.v 3) (.add (.mul 2 (.v 7)) (.v 8))
private noncomputable def fz63:FQC.R:=.eq (.v 2) (.add (.mul 2 (.v 11)) (.v 5))
private noncomputable def fz64:FQC.R:=.eq (.v 4) (.add (.add (.v 6) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fz65:FQC.R:=.lt (.mul 2 (.add (.add (.v 6) (.mul 2 (.v 7))) (.v 10))) (.add (.sub (.add (.add (.mul 2 (.add (.mul 2 (.v 8)) (.v 9))) (.add (.mul 2 (.v 6)) (.v 9))) (.v 0)) (.add (.mul 2 (.v 11)) (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fz66:FQC.R:=.ge (.mul 2 (.v 4)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.v 12)))
private noncomputable def fz67:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 6)) (.v 9))
private noncomputable def fz68:FQC.R:=.eq (.v 3) (.add (.mul 2 (.v 8)) (.v 9))
private noncomputable def fz69:FQC.R:=.eq (.v 4) (.add (.add (.v 6) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fz70:FQC.R:=.le (.add (.add (.mul 4 (.add (.mul 2 (.v 8)) (.v 9))) (.mul 2 (.add (.mul 2 (.v 7)) (.v 9)))) (.v 5)) (.add (.add (.add (.add (.add (.v 7) (.mul 2 (.v 10))) (.v 11)) (.mul 6 (.v 6))) (.v 0)) (.add (.mul 2 (.v 12)) (.v 5)))
private noncomputable def fz71:FQC.R:=.gt (.add (.add (.mul 4 (.v 3)) (.mul 2 (.v 1))) (.v 5)) (.add (.add (.add (.v 4) (.mul 6 (.v 6))) (.v 0)) (.v 2))
private noncomputable def fz72:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 7)) (.v 9))
private noncomputable def fz73:FQC.R:=.eq (.v 2) (.add (.mul 2 (.v 12)) (.v 5))
private noncomputable def fz74:FQC.R:=.eq (.v 4) (.add (.add (.v 7) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fz75:FQC.R:=.lt (.add (.mul 2 (.v 2)) (.v 3)) (.neg (.v 0))
private noncomputable def fz76:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 2)) (.v 3))
private noncomputable def fz77:FQC.R:=.lt (.add (.mul 2 (.v 2)) (.v 1)) (.k 0)
private noncomputable def fz78:FQC.R:=.eq (.v 0) (.add (.mul 2 (.v 2)) (.v 1))
private noncomputable def fz79:FQC.R:=.le (.add (.mul 2 (.v 1)) (.v 2)) (.k 0)
private noncomputable def fz80:FQC.R:=.lt (.k 0) (.v 0)
private noncomputable def fz81:FQC.R:=.eq (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def fz82:FQC.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.k 0)
private noncomputable def fz83:FQC.R:=.eq (.v 0) (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fz84:FQC.R:=.lt (.add (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.v 1)
private noncomputable def fz85:FQC.R:=.le (.v 1) (.v 0)
private noncomputable def fz86:FQC.R:=.lt (.add (.add (.mul 2 (.add (.mul 2 (.v 4)) (.v 5))) (.k 1)) (.v 0)) (.add (.mul 2 (.v 6)) (.v 3))
private noncomputable def fz87:FQC.R:=.le (.v 2) (.add (.add (.mul 2 (.v 1)) (.k 1)) (.v 0))
private noncomputable def fz88:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 4)) (.v 5))
private noncomputable def fz89:FQC.R:=.eq (.v 2) (.add (.mul 2 (.v 6)) (.v 3))
private noncomputable def fz90:FQC.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.k 1)))
private noncomputable def fz91:FQC.R:=.le (.add (.sub (.sub (.add (.add (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 1)) (.v 0)) (.k 2)) (.mul 2 (.v 5))
private noncomputable def fz92:FQC.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.k 1)))
private noncomputable def fz93:FQC.R:=.le (.add (.sub (.add (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 4)) (.v 0)) (.v 2)) (.k 2)) (.mul 2 (.v 5))
private noncomputable def fz94:FQC.R:=.lt (.v 3) (.add (.mul 2 (.v 2)) (.v 1))
private noncomputable def fz95:FQC.R:=.le (.add (.v 0) (.v 1)) (.k 0)
private noncomputable def fz96:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz97:FQC.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0)) (.mul 2 (.k 0)))
private noncomputable def fz98:FQC.R:=.le (.v 0) (.k 0)
private noncomputable def fz99:FQC.R:=.lt (.v 0) (.k 0)
private noncomputable def fz100:FQC.R:=.lt (.mul 2 (.v 5)) (.add (.sub (.add (.add (.mul 2 (.v 3)) (.v 1)) (.v 0)) (.v 2)) (.mul 2 (.k 0)))
private noncomputable def fz101:FQC.R:=.lt (.sub (.v 0) (.v 9)) (.v 3)
private noncomputable def fz102:FQC.R:=.le (.v 6) (.add (.v 8) (.mul 2 (.v 2)))
private noncomputable def fz103:FQC.R:=.eq (.add (.v 1) (.mul 2 (.v 2))) (.add (.add (.v 4) (.mul 2 (.v 7))) (.v 5))
private noncomputable def fz104:FQC.R:=.le (.sub (.sub (.add (.add (.mul 2 (.v 4)) (.v 3)) (.v 5)) (.v 1)) (.v 0)) (.mul 2 (.v 6))
private noncomputable def fz105:FQC.R:=.eq (.v 5) (.k 0)
private noncomputable def fz106:FQC.R:=.eq (.v 7) (.k 0)
private noncomputable def fz107:FQC.R:=.eq (.v 1) (.add (.mul 2 (.v 8)) (.v 9))
private noncomputable def fz108:FQC.R:=.lt (.v 3) (.add (.add (.mul 2 (.v 1)) (.v 0)) (.v 9))
private noncomputable def fz109:FQC.R:=.le (.v 7) (.add (.v 8) (.mul 2 (.v 2)))
private noncomputable def fz110:FQC.R:=.eq (.add (.v 1) (.mul 2 (.v 2))) (.add (.add (.v 4) (.mul 2 (.v 6))) (.v 5))
private noncomputable def fz111:FQC.R:=.le (.sub (.add (.add (.add (.mul 2 (.v 4)) (.v 1)) (.v 5)) (.v 0)) (.v 3)) (.mul 2 (.v 7))
private noncomputable def fz112:FQC.R:=.eq (.v 6) (.k 0)
private noncomputable def fz113:FQC.R:=.lt (.sub (.add (.add (.add (.add (.mul 4 (.v 8)) (.v 5)) (.mul 6 (.v 9))) (.mul 18 (.v 0))) (.v 4)) (.v 11)) (.add (.add (.mul 4 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fz114:FQC.R:=.le (.add (.add (.mul 4 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.add (.add (.add (.add (.v 5) (.mul 6 (.v 9))) (.v 0)) (.v 4)) (.mul 4 (.sub (.mul 2 (.v 10)) (.v 1))))
private noncomputable def fz115:FQC.R:=.le (.v 11) (.v 0)
private noncomputable def fz116:FQC.R:=.lt (.sub (.add (.add (.add (.add (.mul 5 (.v 8)) (.mul 2 (.v 5))) (.mul 6 (.v 9))) (.mul 22 (.v 0))) (.v 4)) (.v 11)) (.add (.add (.mul 5 (.v 6)) (.mul 2 (.v 2))) (.v 7))
private noncomputable def fz117:FQC.R:=.le (.add (.add (.mul 5 (.sub (.v 1) (.add (.v 2) (.mul 2 (.v 3))))) (.mul 2 (.v 2))) (.v 7)) (.sub (.add (.add (.add (.add (.mul 2 (.v 5)) (.mul 6 (.v 9))) (.mul 2 (.v 0))) (.v 4)) (.mul 5 (.sub (.mul 2 (.v 10)) (.v 1)))) (.v 11))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1],[1,1]⟩,⟨[fz0,fz1],[1,1]⟩,⟨[fz0,fz1],[1,1]⟩]
private theorem fzk0:FQC.allOk 2 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz2,fz3],[1,(-1)]⟩,⟨[fz4,fz3],[1,1]⟩,⟨[fz2,fz3],[1,(-1)]⟩,⟨[fz4,fz3],[1,1]⟩,⟨[fz90,fz91,fz55],[1,1,(-1)]⟩,⟨[fz92,fz93,fz55],[1,1,(-1)]⟩,⟨[fz97,fz34,fz55],[1,1,(-1)]⟩,⟨[fz92,fz93,fz55],[1,1,(-1)]⟩,⟨[fz90,fz91,fz55],[1,1,(-1)]⟩,⟨[fz100,fz31,fz55],[1,1,(-1)]⟩,⟨[fz97,fz34,fz55],[1,1,(-1)]⟩,⟨[fz100,fz31,fz55],[1,1,(-1)]⟩,⟨[fz97,fz34,fz55],[1,1,(-1)]⟩,⟨[fz100,fz31,fz55],[1,1,(-1)]⟩,⟨[fz2,fz3],[1,(-1)]⟩,⟨[fz4,fz3],[1,1]⟩]
private theorem fzk1:FQC.allOk 6 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz5,fz6,fz7,fz8,fz9],[1,1,(-1),2,2]⟩,⟨[fz10,fz6,fz11,fz12,fz13],[1,1,(-1),2,2]⟩,⟨[fz17,fz6,fz11,fz18,fz13],[1,1,(-1),2,2]⟩,⟨[fz19,fz6,fz7,fz20,fz9],[1,1,(-1),2,2]⟩,⟨[fz5,fz6,fz7,fz8,fz9],[1,1,(-1),2,2]⟩,⟨[fz10,fz6,fz11,fz12,fz13],[1,1,(-1),2,2]⟩,⟨[fz17,fz6,fz11,fz18,fz13],[1,1,(-1),2,2]⟩,⟨[fz19,fz6,fz7,fz20,fz9],[1,1,(-1),2,2]⟩,⟨[fz101,fz102,fz103,fz104,fz105,fz106,fz107],[1,2,2,1,1,4,(-1)]⟩,⟨[fz108,fz109,fz110,fz111,fz105,fz112,fz107],[1,2,2,1,1,4,(-1)]⟩,⟨[fz5,fz6,fz7,fz8,fz9],[1,1,(-1),2,2]⟩,⟨[fz10,fz6,fz11,fz12,fz13],[1,1,(-1),2,2]⟩,⟨[fz17,fz6,fz11,fz18,fz13],[1,1,(-1),2,2]⟩,⟨[fz19,fz6,fz7,fz20,fz9],[1,1,(-1),2,2]⟩]
private theorem fzk2:FQC.allOk 10 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz14,fz15,fz16],[1,1,1]⟩,⟨[fz14,fz15,fz16],[1,1,1]⟩,⟨[fz77,fz16,fz78],[1,1,1]⟩,⟨[fz79,fz80,fz81],[1,1,1]⟩,⟨[fz14,fz15,fz16],[1,1,1]⟩]
private theorem fzk3:FQC.allOk 3 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz21,fz22,fz23,fz24],[1,1,5,5]⟩]
private theorem fzk4:FQC.allOk 11 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz25,fz26,fz27,fz28],[1,4,1,2]⟩,⟨[fz40,fz41,fz42],[1,1,1]⟩,⟨[fz43,fz41,fz42],[1,(-1),(-1)]⟩,⟨[fz56,fz57,fz58,fz1],[1,1,1,1]⟩,⟨[fz94,fz1,fz95,fz57,fz96],[1,0,1,(-1),1]⟩,⟨[fz94,fz1,fz95,fz57,fz96],[1,0,1,(-1),1]⟩]
private theorem fzk5:FQC.allOk 5 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz29,fz30,fz31],[1,1,1]⟩,⟨[fz86,fz87,fz88,fz89],[1,1,2,(-1)]⟩]
private theorem fzk6:FQC.allOk 7 fzc6=true:=by decide +kernel
@[reducible] private noncomputable def fzc7:List FQC.C:=[⟨[fz32,fz33,fz34,fz35,fz36,fz16,fz37,fz38],[0,3,1,2,1,3,2,(-12)]⟩,⟨[fz39,fz33,fz34,fz35,fz36,fz16,fz37,fz38],[0,3,1,2,1,3,2,(-12)]⟩,⟨[fz54,fz35,fz55],[1,1,(-4)]⟩]
private theorem fzk7:FQC.allOk 8 fzc7=true:=by decide +kernel
@[reducible] private noncomputable def fzc8:List FQC.C:=[⟨[fz44,fz45],[1,1]⟩,⟨[fz46,fz45],[1,(-1)]⟩,⟨[fz47,fz48,fz49],[1,1,(-1)]⟩,⟨[fz50,fz48,fz49],[1,(-1),1]⟩,⟨[fz51,fz52],[1,1]⟩,⟨[fz53,fz52],[1,(-1)]⟩,⟨[fz51,fz52],[1,1]⟩,⟨[fz53,fz52],[1,(-1)]⟩,⟨[fz75,fz36,fz76],[1,1,1]⟩,⟨[fz82,fz16,fz83],[1,1,1]⟩,⟨[fz84,fz85,fz83],[1,1,1]⟩,⟨[fz84,fz85,fz83],[1,1,1]⟩]
private theorem fzk8:FQC.allOk 4 fzc8=true:=by decide +kernel
@[reducible] private noncomputable def fzc9:List FQC.C:=[⟨[fz59,fz60,fz61,fz62,fz63,fz64],[1,1,1,(-2),(-1),2]⟩,⟨[fz65,fz66,fz67,fz68,fz63,fz69],[1,1,(-1),(-2),1,2]⟩,⟨[fz70,fz71,fz72,fz68,fz73,fz74],[1,1,2,4,(-1),(-1)]⟩]
private theorem fzk9:FQC.allOk 13 fzc9=true:=by decide +kernel
@[reducible] private noncomputable def fzc10:List FQC.C:=[⟨[fz80,fz16,fz98],[1,0,1]⟩,⟨[fz99,fz16,fz98],[1,1,0]⟩,⟨[fz80,fz16,fz98],[1,0,1]⟩,⟨[fz99,fz16,fz98],[1,1,0]⟩]
private theorem fzk10:FQC.allOk 1 fzc10=true:=by decide +kernel
@[reducible] private noncomputable def fzc11:List FQC.C:=[⟨[fz113,fz114,fz23,fz24,fz115],[1,1,4,4,1]⟩,⟨[fz116,fz117,fz23,fz24],[1,1,5,5]⟩]
private theorem fzk11:FQC.allOk 12 fzc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
section
set_option maxHeartbeats 350000
set_option maxRecDepth 4600
private theorem penalty_bound_311 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
theorem first_six6441 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
  5*loss+2*o+a%2≤5*k+2*P+6*C+22*i+a:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQC.f2 fzk0 0 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 0 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 1 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 0 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 1 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQC.f3 fzk3 0 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 2 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 3 ⟨ζ,hr',ht,hpb,hb,trivial⟩
   have hcap:4*C≥2*sig+2*o+e+i-a-3:=by clear * - hcq hQ; omega
   by_contra bad
   have small:a+15*e+5*i<9+2*(a%2):=by clear * - hcap bad hP; omega
   have e0:e=0:=by clear * - small hs ha he site; omega
   have os:o%2=sig%2:=by clear * - ht e0; omega
   have ap:a%2=(sig+i)%2:=by clear * - hr'; omega
   let c:ℤ:=o%2
   let A:ℤ:=(a-i-c)/2
   have hc:c=0∨c=1:=by clear * - c; unfold c; omega
   have form:a=2*A+i+c:=by unfold A c; clear * - os ap; omega
   have cp:2*P≥2*sig+2*A-2*(o/2):=by unfold c at form; clear * - hP form e0; omega
   have cv:2*C≥sig-c+2*(o/2)+2*((c-A)/2):=by
    unfold c at *; clear * - form hcq hQ os e0; omega
   have test:4*A+3*i-4*c-a%2+6*((c-A)/2)<0:=by
    unfold c at *; clear * - bad e0 cp form cv; omega
   have posA:a>0∧A≥0:=by clear * - form test hc site ha; omega
   by_cases xp:0< x
   ·have tmp:=extra posA.1 xp
    have cv2:2*C≥sig-c+2*(o/2)+2*((c-A+1)/2):=by
     unfold c at *; clear * - form hcq tmp os e0; omega
    have test2:4*A+3*i-4*c-a%2+6*((c-A+1)/2)<0:=by
     unfold c at *; clear * - bad e0 cp form cv2; omega
    have specs:A=1∧a=3∧c=1∧i=0:=by clear * - form test2 hc site ha; omega
    by_cases more:0< h+i
    ·have mp:=moreP more xp
     unfold c at *; clear * - bad mp cv2 specs e0; omega
    ·unfold c at *; clear * - more specs hah hy cp hcp bad e0 os; omega
   ·have lim:a≤ i-o%2∨2*o+i+o%2≤ a:=by
     clear * - oddMin ht hP hQ e0 hx xp; omega
    rcases lim with l|l
    ·unfold c at *; clear * - l form test site ha; omega
    ·have col:2*C≥2*(o/2)+sig+o%2:=by
      unfold c at *; clear * - l cp hcp os form; omega
     unfold c at *; clear * - col cp bad e0 os form posA site; omega
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQC.f11 fzk4 0 ⟨ζ,core,hl,hk,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(i=0∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad site ab
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega
private theorem first_four_six_core (oq c sq aq ar p2 pr q2 qr C i dp dq : ℤ)
  (hpar : (i=0∧c=0∧ar=0)∨(i=0∧c=1∧ar=1)∨(i=1∧c=0∧ar=1)∨(i=1∧c=1∧ar=0))
  (hpr : pr=0∨pr=1) (hqr : qr=0∨qr=1)
  (hc1 : oq+p2≤C) (hc2 : oq+q2≤C)
  (hpB : 2*(oq+2*p2+pr) ≥ 2*(2*sq+c)+(2*aq+ar)-(2*oq+c)-i+2*dp)
  (hqB : 2*(oq+2*q2+qr) ≥ 2*(2*sq+c)+(2*oq+c)+i-(2*aq+ar)+2*dq)
  (hbad : 4*(2*sq+c)+2*(2*oq+c)+ar > (oq+2*p2+pr)+6*C+i+(2*aq+ar))
  (ho : -i≤2*oq+c) (ha : 0≤2*aq+ar) (hs : 0<2*sq+c)
  (hP0 : 0≤oq+2*p2+pr) (hPoq : oq≤oq+2*p2+pr) (hQoq : oq≤oq+2*q2+qr)
  (hab : 2*aq+ar≤2*(2*oq+c)+1+i)
  (extra : (dp=1∧dq=1∧0<2*aq+ar) ∨ (dp=0∧dq=1∧0<2*aq+ar∧2*(2*oq+c)+i≤2*aq+ar) ∨
           (dp=1∧dq=0∧2*aq+ar=0) ∨ (dp=0∧dq=0∧2*aq+ar=0∧2*(2*oq+c)+i≤2*aq+ar) ∨
           (dp=0∧dq=0∧(2*aq+ar≤i-c∨2*(2*oq+c)+i+c≤2*aq+ar))) : False := by
 rcases hpar with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
 rcases hpr with rfl|rfl <;> rcases hqr with rfl|rfl <;>
 rcases extra with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,h|h⟩ <;> omega

theorem first_four_six6461 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
  4*loss+2*o+a%2≤4*k+P+6*C+18*i+a-b:=by
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty_bound_311 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQC.f2 fzk0 1 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty_bound_311 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 2 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 3 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 4 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 5 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQC.f3 fzk3 1 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 6 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
   intro ap xp
   have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 7 ⟨ζ,hr',ht,hpb,hb,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:4*sig+2*o+a%2≤P+6*C+i+a+4*e:=by
   have hcq':2*Q+o-3≤4*C:=by
    have h1:o-1≤2*(o/2):=by clear * -; omega
    have h2:Q-o/2-1≤2*((Q-o/2)/2):=by clear * -; omega
    exact Int.not_lt.mp fun ζ=>FQC.f5 fzk5 0 ⟨ζ,hcq,h1,h2,trivial⟩
   have hcapQ:4*C≥2*sig+2*o+e+i-a-3:=by exact Int.not_lt.mp fun ζ=>FQC.f7 fzk6 0 ⟨ζ,hcq',hQ,trivial⟩
   by_contra bad
   have e0:e=0:=by
    rcases he with e0|e1
    · exact e0
    · have ha2 : a % 2 ≤ 1 := by clear * -; omega
      have hi0 : 0 ≤ i := by rcases site with rfl|rfl <;> norm_num
      exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f8 fzk7 0 ⟨ζ,hcapQ,hP,(Int.not_le.mp bad),ho,hi0,ha2,e1,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f8 fzk7 1 ⟨ζ,hcapQ,hP,(Int.not_le.mp bad),ho,hi0,ha2,e1,trivial⟩)
   have os:o%2=sig%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-sig=2*(x-g) by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f5 fzk5 1 ⟨ζ,ht,e0,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f5 fzk5 2 ⟨ζ,ht,e0,trivial⟩)]; exact Int.mul_emod_right 2 _)
   have ap:a%2=(sig+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(sig+i)=2*(-R-sig-i) by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 0 ⟨ζ,hr',trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 1 ⟨ζ,hr',trivial⟩)]; exact Int.mul_emod_right 2 _)
   have hpar : (i=0∧o%2=0∧a%2=0)∨(i=0∧o%2=1∧a%2=1)∨(i=1∧o%2=0∧a%2=1)∨(i=1∧o%2=1∧a%2=0) := by
    have ho2:o%2=0∨o%2=1:=by clear * -; omega
    have ha2:a%2=0∨a%2=1:=by clear * -; omega
    have hs2:sig%2=o%2:=os.symm
    rcases site with rfl|rfl
    · rw[add_zero,hs2] at ap; rcases ho2 with h1|h1 <;> [left; (right; left)] <;> exact ⟨rfl,h1,ap.trans h1⟩
    · have hsi:(sig+1)%2=1-o%2:=by
       have : (sig+1)%2=(sig%2+1)%2 := Int.add_emod sig 1 2
       rw[this,hs2]; rcases ho2 with h1|h1 <;> rw[h1] <;> decide
      rw[hsi] at ap
      rcases ho2 with h1|h1
      · right; right; left; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
      · right; right; right; exact ⟨rfl,h1,by rw[ap,h1]; decide⟩
   have hoq:o=2*(o/2)+o%2:=by clear * -; omega
   have hsig:sig=2*(sig/2)+o%2:=by have h2:sig=2*(sig/2)+sig%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 2 ⟨ζ,h2,os,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 3 ⟨ζ,h2,os,trivial⟩)
   have haq:a=2*(a/2)+a%2:=by clear * -; omega
   have hPe:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 4 ⟨ζ,h2,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 5 ⟨ζ,h2,trivial⟩)
   have hQe:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear * -; omega); exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 6 ⟨ζ,h2,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f4 fzk8 7 ⟨ζ,h2,trivial⟩)
   have hpr:(P-o/2)%2=0∨(P-o/2)%2=1:=by clear * -; omega
   have hqr:(Q-o/2)%2=0∨(Q-o/2)%2=1:=by clear * -; omega
   have hbad':4*sig+2*o+a%2>P+6*C+i+a:=by exact Int.not_le.mp fun ζ=>FQC.f8 fzk7 2 ⟨ζ,(Int.not_le.mp bad),e0,trivial⟩
   have hab:a≤2*o+1+i:=by exact Int.not_lt.mp fun ζ=>FQC.f5 fzk5 3 ⟨ζ,hah,hy',hh,trivial⟩
   have apply_core (dp dq:ℤ) (hpB:2*P≥2*sig+a-o-i+2*dp) (hqB:2*Q≥2*sig+o+i-a+2*dq)
     (hextra : (dp=1∧dq=1∧0<a) ∨ (dp=0∧dq=1∧0<a∧2*o+i≤a) ∨
               (dp=1∧dq=0∧a=0) ∨ (dp=0∧dq=0∧a=0∧2*o+i≤a) ∨
               (dp=0∧dq=0∧(a≤i-o%2∨2*o+i+o%2≤a))) : False :=
    first_four_six_core (o/2) (o%2) (sig/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     hpar hpr hqr hcp hcq
     (by exact Int.not_lt.mp fun ζ=>FQC.f13 fzk9 0 ⟨ζ,hpB,hoq,hsig,haq,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f13 fzk9 1 ⟨ζ,hqB,hoq,hsig,haq,hQe,trivial⟩)
     (by exact Int.not_le.mp fun ζ=>FQC.f13 fzk9 2 ⟨ζ,hbad',hoq,hsig,haq,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f4 fzk8 8 ⟨ζ,ho,hoq,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f3 fzk3 2 ⟨ζ,ha,haq,trivial⟩)
     (by exact Int.not_le.mp fun ζ=>FQC.f3 fzk3 3 ⟨ζ,hs,hsig,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f4 fzk8 9 ⟨ζ,hp,hPe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f4 fzk8 10 ⟨ζ,hp',hPe,trivial⟩)
     (by exact Int.not_lt.mp fun ζ=>FQC.f4 fzk8 11 ⟨ζ,hq,hQe,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f7 fzk6 1 ⟨ζ,hab,hoq,haq,trivial⟩)
     (by rw[←hoq,←haq]; exact hextra)
   by_cases xp:0< x
   ·by_cases ha0:0< a
    ·have hQ2:=extra ha0 xp
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 1 (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 4 ⟨ζ,hP2,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 5 ⟨ζ,hQ2,e0,trivial⟩) (Or.inl ⟨rfl,rfl,ha0⟩)
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp fun ζ=>FQC.f5 fzk5 4 ⟨ζ,hh,(Int.not_lt.mp hh0),hah,hy,trivial⟩
      exact apply_core 0 1 (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 6 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 7 ⟨ζ,hQ2,e0,trivial⟩) (Or.inr (Or.inl ⟨rfl,rfl,ha0,hh1⟩))
    ·have ha1:a=0:=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f1 fzk10 0 ⟨ζ,ha,(Int.not_lt.mp ha0),trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f1 fzk10 1 ⟨ζ,ha,(Int.not_lt.mp ha0),trivial⟩)
     by_cases hh0:0< h+i
     ·have hP2:=moreP hh0 xp
      exact apply_core 1 0 (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 8 ⟨ζ,hP2,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 9 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1⟩)))
     ·have hh1:2*o+i≤a:=by exact Int.not_lt.mp fun ζ=>FQC.f5 fzk5 5 ⟨ζ,hh,(Int.not_lt.mp hh0),hah,hy,trivial⟩
      exact apply_core 0 0 (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 10 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 11 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ha1,hh1⟩))))
   ·have hx0:x=0:=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f1 fzk10 2 ⟨ζ,hx,(Int.not_lt.mp xp),trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f1 fzk10 3 ⟨ζ,hx,(Int.not_lt.mp xp),trivial⟩)
    have lim:a≤i-o%2∨2*o+i+o%2≤a:=by
     rcases le_total P Q with hpq|hpq
     · rw[min_eq_left hpq] at oddMin; left; exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 8 ⟨ζ,oddMin,ht,hP,e0,hx0,hoq,trivial⟩
     · rw[min_eq_right hpq] at oddMin; right; exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 9 ⟨ζ,oddMin,ht,hQ,e0,hx0,hoq,trivial⟩
    exact apply_core 0 0 (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 12 ⟨ζ,hP,e0,trivial⟩) (by exact Int.not_lt.mp fun ζ=>FQC.f6 fzk1 13 ⟨ζ,hQ,e0,trivial⟩) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,lim⟩))))
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQC.f12 fzk11 0 ⟨ζ,core,hl,hk,allow.2,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab allow one
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(i=0∧o=1∧a≤1)∨(b=1∧o=1∧a≤1)∨(i=1∧o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad site ab allow
   rcases site with h|h<;>omega
  rcases exc with ⟨i0,oo,aa⟩|⟨b1,oo,aa⟩|⟨i1,oo,aa⟩
  ·apply pos i0 oo aa
   all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep allow; omega
  ·have kk:k= -2∧loss=2:=by clear * - oo aa bad ha hm hk hl hp hc deep b1 allow site;omega
   have:=one b1 oo kk.1 kk.2
   omega
  ·apply neg oo aa
   all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep allow; omega
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
private theorem penalty46 (x h:ℤ) (hx:0≤x) (hh:0≤h) :
  (max 0 (x-h)+1)/2≤x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 ·rw[max_eq_right h₁]; omega
 ·rw[max_eq_left h₁]; omega
theorem first_order_bonus46 (i o g a h y m k P Q C loss R:ℤ)
  (site:i=0∨i=1)
  (orders : -i≤o∧0≤g∧0≤a ∧ -i≤h ∧
   a+h=2*o+y∧0≤y∧y≤1)
  (plane:let th:=o+2*g
       0 ≤ m∧m≤2*th∧2*((m+1)/2)-2*i≤k ∧
        loss ≤ max 0 (2*m-th)+2*i)
  (payers:0≤P∧o/2≤P∧o/2≤Q ∧
   o/2+(P-o/2)/2≤C∧o/2+(Q-o/2)/2≤C)
  (oddMin:min P Q≤o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m → th-m-i-a=2*R ∧
       g-i-R-(max 0 (th-e-h-i)+1)/2≤P ∧
       o+g-a-R-(max 0 (th-e-a)+1)/2≤Q)
  (neg:o = -1 → a=0 → k= -2 → loss=2 → False)
  (pos:i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
  (b:ℤ) (allow:0≤ b∧b≤ i) (one:b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
  5*loss+2*o+a%2≤5*k+2*P+6*C+22*i+a-b:=by
 by_cases z:b=0
 ·rw[z,sub_zero]
  exact first_six6441 i o g a h y m k P Q C loss R site orders plane payers oddMin pole neg pos
 have b1:b=1∧i=1:=by clear * - site allow z; omega
 dsimp only at plane pole
 rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
 rcases plane with ⟨hm,hm',hk,hl⟩
 rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases deep:o+2*g < m
 ·let sig:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2
  let e:=2*((m+1)/2)-m
  obtain ⟨hr,hb,hw⟩:=pole deep
  have hx:0≤x:=by dsimp[x]; clear * - hm hm'; omega
  have he:e=0∨e=1:=by dsimp[e]; clear * - m; omega
  have hB:=penalty46 x (h+i) hx (by exact Int.not_lt.mp fun ζ=>FQC.f2 fzk0 2 ⟨ζ,hh,trivial⟩)
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=penalty46 x a hx ha
  change g-i-R-(max 0 (x-h-i)+1)/2≤P at hb
  change o+g-a-R-(max 0 (x-a)+1)/2≤Q at hw
  have ht:o+2*g=sig+2*x+e:=by dsimp[x,sig,e]; ring
  have hr':2*R = -sig-i-a:=by dsimp[sig]; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 14 ⟨ζ,hr,trivial⟩) (Int.not_lt.mp fun ζ=>FQC.f6 fzk1 15 ⟨ζ,hr,trivial⟩)
  have hP:2*sig+a+e-o-i≤2*P:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 10 ⟨ζ,hr',ht,hB,hb,trivial⟩
  have hQ:2*sig+o+e+i-a≤2*Q:=by exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 11 ⟨ζ,hr',ht,hA,hw,trivial⟩
  have hpos:0≤2*m-(o+2*g):=by exact Int.not_lt.mp fun ζ=>FQC.f3 fzk3 4 ⟨ζ,deep,hm,trivial⟩
  rw[max_eq_right hpos] at hl
  have extra:0<a → 0<x → 2*sig+o+e+i-a+2≤2*Q:=by
   intro ap xp
   have hpa:(max 0 (x-a)+1)/2≤x-1:=by clear * - ap xp; omega
   exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 12 ⟨ζ,hr',ht,hpa,hw,trivial⟩
  have hs:0<sig:=by clear * - deep sig; unfold sig; omega
  have core:5*sig+2*o+a%2≤2*P+6*C+2*i+a+5*e-b:=by
   have moreP:0<h+i → 0<x → 2*sig+a+e-o-i+2≤2*P:=by
    intro ap xp
    have hpb:(max 0 (x-h-i)+1)/2≤x-1:=by clear * - ap xp; omega
    exact Int.not_lt.mp fun ζ=>FQC.f10 fzk2 13 ⟨ζ,hr',ht,hpb,hb,trivial⟩
   have hcap:4*C≥2*sig+2*o+e+i-a-3:=by clear * - hcq hQ; omega
   by_contra bad
   have small:a+15*e+3*i<9+2*(a%2):=by clear * - hcap bad hP b1; omega
   have e0:e=0:=by clear * - small hs ha he site; omega
   have os:o%2=sig%2:=by clear * - ht e0; omega
   have ap:a%2=(sig+i)%2:=by clear * - hr'; omega
   have lim:x=0 → a≤ i-o%2∨2*o+i+o%2≤ a:=by
    intro xx
    clear * - oddMin ht hP hQ e0 xx
    omega
   clear * - b1 bad lim ho hP hQ ha e0 hx os ap hs extra moreP small hcp hcq hh hah hy hy'
   by_cases xp:0< x
   ·by_cases aa:0< a
    ·have:=extra aa xp
     omega
    ·omega
   ·have qq:=lim (by omega)
    have aa:a≤2*o+1+i:=by clear * - hah hy' hh; omega
    have pair:a=1-o%2∨a=2*o+1+o%2:=by clear * - qq aa ha ap os b1; omega
    clear * - pair ho ha hs b1 bad hP hQ e0 os ap hcp hcq
    have odd:o%2=0∨o%2=1:=by omega
    rcases pair with h|h<;>rcases odd with z|z<;>omega
  dsimp only[sig,e] at core
  exact Int.not_lt.mp fun ζ=>FQC.f12 fzk11 1 ⟨ζ,core,hl,hk,trivial⟩
 ·have hc:o/2≤C:=by clear * - hcp hp'; omega
  have ab:a≤2*o+1+i:=by omega
  have bound:loss≤k+4*i:=by clear * - hk hl hm deep; omega
  by_contra bad
  have exc:(o=1∧a≤1)∨(o= -1∧a=0):=by
   clear * - hp hp' hc bound ho ha bad b1 ab
   omega
  rcases exc with ⟨oo,aa⟩|⟨oo,aa⟩
  ·have kk:k= -2∧loss=2:=by clear * - oo aa bad ha hm hk hl hp hc deep b1 hg;omega
   have:=one b1.1 oo kk.1 kk.2
   omega
  ·apply neg oo aa
   all_goals clear * - b1 oo aa bad ha hm hk hl hp hc deep; omega
