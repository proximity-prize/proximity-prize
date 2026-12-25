import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.mul 4 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fz1:FQC.R:=.eq (.mulr (.v 1) 4) (.mul 4 (.v 0))
private noncomputable def fz2:FQC.R:=.lt (.mul 4 (.v 0)) (.mul 4 (.v 1))
private noncomputable def fz3:FQC.R:=.lt (.mul 5 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fz4:FQC.R:=.eq (.mulr (.v 1) 5) (.mul 4 (.v 0))
private noncomputable def fz5:FQC.R:=.lt (.mul 4 (.v 0)) (.mul 5 (.v 1))
private noncomputable def fz6:FQC.R:=.lt (.mul 6 (.v 1)) (.mul 4 (.v 0))
private noncomputable def fz7:FQC.R:=.eq (.mulr (.v 1) 6) (.mul 4 (.v 0))
private noncomputable def fz8:FQC.R:=.lt (.mul 4 (.v 0)) (.mul 6 (.v 1))
private noncomputable def fz9:FQC.R:=.lt (.mul 4 (.add (.v 1) (.add (.sub (.v 2) (.v 3)) (.v 4)))) (.v 0)
private noncomputable def fz10:FQC.R:=.eq (.v 0) (.mul 4 (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fz11:FQC.R:=.lt (.v 0) (.mul 4 (.add (.v 1) (.add (.sub (.v 2) (.v 3)) (.v 4))))
private noncomputable def fz12:FQC.R:=.lt (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.k 0))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 9))) (.mul 10 (.v 0))) (.sub (.mul 260 (.v 4)) (.mul 260 (.v 5)))
private noncomputable def fz13:FQC.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.k 0))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 9))) (.mul 260 (.v 5))) (.mul 260 (.v 4))) (.mul 10 (.v 0)))
private noncomputable def fz14:FQC.R:=.lt (.sub (.v 2) (.v 3)) (.v 1)
private noncomputable def fz15:FQC.R:=.eq (.mulr (.v 0) 0) (.mul 4 (.add (.sub (.add (.k 0) (.v 1)) (.v 2)) (.v 3)))
private noncomputable def fz16:FQC.R:=.lt (.v 1) (.sub (.v 2) (.v 3))
private noncomputable def fz17:FQC.R:=.lt (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4))) (.v 0)
private noncomputable def fz18:FQC.R:=.eq (.v 1) (.k 0)
private noncomputable def fz19:FQC.R:=.lt (.v 0) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fz20:FQC.R:=.lt (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.v 9))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 10))) (.mul 10 (.v 0))) (.sub (.mul 260 (.v 4)) (.mul 260 (.v 5)))
private noncomputable def fz21:FQC.R:=.le (.k 0) (.sub (.add (.add (.add (.add (.sub (.sub (.sub (.add (.mul 104 (.v 1)) (.mul 95 (.v 2))) (.mul 57 (.v 3))) (.mul 54 (.v 9))) (.mul 38 (.v 6))) (.mul 15 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 10))) (.mul 260 (.v 5))) (.mul 260 (.v 4)))
private noncomputable def fz22:FQC.R:=.le (.k 0) (.v 0)
private noncomputable def fz23:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 53 (.v 2))) (.mul 36 (.v 6))) (.mul 42 (.v 4))) (.mul 22 (.v 5))) (.mul 6 (.v 8))) (.mul 9 (.v 9))) (.sub (.mul 79 (.v 3)) (.mul 51 (.v 7)))
private noncomputable def fz24:FQC.R:=.le (.v 6) (.v 2)
private noncomputable def fz25:FQC.R:=.le (.v 0) (.v 6)
private noncomputable def fz26:FQC.R:=.le (.k 16) (.v 0)
private noncomputable def fz27:FQC.R:=.le (.neg (.v 7)) (.v 1)
private noncomputable def fz28:FQC.R:=.le (.v 4) (.k 1)
private noncomputable def fz29:FQC.R:=.le (.k 0) (.v 7)
private noncomputable def fz30:FQC.R:=.le (.add (.v 3) (.v 7)) (.k 1)
private noncomputable def fz31:FQC.R:=.le (.neg (.v 0)) (.v 8)
private noncomputable def fz32:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz33:FQC.R:=.le (.k 0) (.v 9)
private noncomputable def fz34:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 53 (.v 2))) (.mul 36 (.v 7))) (.mul 42 (.v 5))) (.mul 22 (.v 6))) (.mul 6 (.v 9))) (.mul 9 (.v 10))) (.sub (.mul 79 (.v 4)) (.mul 51 (.v 8)))
private noncomputable def fz35:FQC.R:=.eq (.v 7) (.v 0)
private noncomputable def fz36:FQC.R:=.le (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))) (.v 7)
private noncomputable def fz37:FQC.R:=.le (.sub (.mul 4 (.v 4)) (.mul 3 (.v 8))) (.sub (.mul 2 (.v 1)) (.v 3))
private noncomputable def fz38:FQC.R:=.le (.k 0) (.v 6)
private noncomputable def fz39:FQC.R:=.le (.neg (.v 0)) (.v 9)
private noncomputable def fz40:FQC.R:=.le (.v 5) (.k 1)
private noncomputable def fz41:FQC.R:=.le (.k 0) (.v 11)
private noncomputable def fz42:FQC.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 7)) (.v 11)) (.v 2))
private noncomputable def fz43:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz44:FQC.R:=.le (.add (.v 4) (.v 8)) (.k 1)
private noncomputable def fz45:FQC.R:=.le (.k 0) (.v 8)
private noncomputable def fz46:FQC.R:=.le (.v 3) (.sub (.add (.mul 2 (.v 2)) (.v 8)) (.mul 4 (.v 4)))
private noncomputable def fz47:FQC.R:=.le (.v 4) (.v 11)
private noncomputable def fz48:FQC.R:=.le (.k 0) (.v 10)
private noncomputable def fz49:FQC.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.v 7)
private noncomputable def fz50:FQC.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 5))) (.mul 5 (.v 8))) (.k 2))
private noncomputable def fz51:FQC.R:=.le (.mul 2 (.v 7)) (.add (.sub (.v 1) (.v 2)) (.v 3))
private noncomputable def fz52:FQC.R:=.le (.mul 2 (.v 7)) (.mul 3 (.v 6))
private noncomputable def fz53:FQC.R:=.le (.add (.mul 15 (.v 7)) (.mul 12 (.v 0))) (.mul 30 (.v 6))
private noncomputable def fz54:FQC.R:=.le (.mul 2 (.v 0)) (.v 7)
private noncomputable def fz55:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 2 (.v 0)) (.mul 8 (.v 1))) (.mul 6 (.v 5))) (.mul 6 (.v 3))) (.mul 4 (.v 4))) (.mul 1 (.add (.v 7) (.v 8)))) (.sub (.mul 12 (.v 2)) (.mul 12 (.v 6)))
private noncomputable def fz56:FQC.R:=.le (.sub (.mul 12 (.v 2)) (.mul 12 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 2 (.v 0)) (.mul 8 (.v 1))) (.mul 6 (.v 5))) (.mul 6 (.v 3))) (.mul 4 (.v 4))) (.mul 1 (.v 7)))
private noncomputable def fz57:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 13 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.add (.v 7) (.v 8)))) (.mul 7 (.v 9))) (.sub (.mul 25 (.v 2)) (.mul 3 (.v 6)))
private noncomputable def fz58:FQC.R:=.le (.sub (.mul 25 (.v 2)) (.mul 3 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 13 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.v 7))) (.mul 7 (.v 9)))
private noncomputable def fz59:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 10 (.v 0)) (.mul 62 (.v 1))) (.mul 42 (.v 5))) (.mul 68 (.v 3))) (.mul 27 (.v 4))) (.mul 7 (.add (.v 7) (.v 8)))) (.sub (.mul 144 (.v 2)) (.mul 10 (.v 6)))
private noncomputable def fz60:FQC.R:=.le (.sub (.mul 144 (.v 2)) (.mul 10 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 10 (.v 0)) (.mul 62 (.v 1))) (.mul 42 (.v 5))) (.mul 68 (.v 3))) (.mul 27 (.v 4))) (.mul 7 (.v 7)))
private noncomputable def fz61:FQC.R:=.lt (.add (.add (.add (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 5 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.add (.v 7) (.v 8)))) (.sub (.mul 40 (.v 2)) (.mul 3 (.v 6)))
private noncomputable def fz62:FQC.R:=.le (.sub (.mul 40 (.v 2)) (.mul 3 (.v 6))) (.add (.add (.add (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 5 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fz63:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 20 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.add (.v 7) (.v 8)))) (.mul 25 (.v 9))) (.sub (.mul 24 (.v 2)) (.mul 3 (.v 6)))
private noncomputable def fz64:FQC.R:=.le (.sub (.mul 24 (.v 2)) (.mul 3 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 17 (.v 1))) (.mul 12 (.v 5))) (.mul 20 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.v 7))) (.mul 25 (.v 9)))
private noncomputable def fz65:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 59 (.v 0)) (.mul 364 (.v 1))) (.mul 252 (.v 5))) (.mul 423 (.v 3))) (.mul 152 (.v 4))) (.mul 42 (.add (.v 7) (.v 8)))) (.mul 381 (.v 9))) (.sub (.mul 512 (.v 2)) (.mul 59 (.v 6)))
private noncomputable def fz66:FQC.R:=.le (.sub (.mul 512 (.v 2)) (.mul 59 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 59 (.v 0)) (.mul 364 (.v 1))) (.mul 252 (.v 5))) (.mul 423 (.v 3))) (.mul 152 (.v 4))) (.mul 42 (.v 7))) (.mul 381 (.v 9)))
private noncomputable def fz67:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 18 (.v 1))) (.mul 12 (.v 5))) (.mul 21 (.v 3))) (.mul 10 (.v 4))) (.mul 2 (.add (.v 7) (.v 8)))) (.sub (.mul 26 (.v 2)) (.mul 3 (.v 6)))
private noncomputable def fz68:FQC.R:=.le (.sub (.mul 26 (.v 2)) (.mul 3 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 3 (.v 0)) (.mul 18 (.v 1))) (.mul 12 (.v 5))) (.mul 21 (.v 3))) (.mul 10 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fz69:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 57 (.v 0)) (.mul 365 (.v 1))) (.mul 252 (.v 5))) (.mul 422 (.v 3))) (.mul 153 (.v 4))) (.mul 42 (.add (.v 7) (.v 8)))) (.mul 506 (.v 9))) (.sub (.mul 511 (.v 2)) (.mul 389 (.v 6)))
private noncomputable def fz70:FQC.R:=.le (.sub (.mul 511 (.v 2)) (.mul 389 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 57 (.v 0)) (.mul 365 (.v 1))) (.mul 252 (.v 5))) (.mul 422 (.v 3))) (.mul 153 (.v 4))) (.mul 42 (.v 7))) (.mul 506 (.v 9)))
private noncomputable def fz71:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 15 (.v 0)) (.mul 96 (.v 1))) (.mul 66 (.v 5))) (.mul 110 (.v 3))) (.mul 40 (.v 4))) (.mul 11 (.add (.v 7) (.v 8)))) (.mul 91 (.v 9))) (.sub (.mul 135 (.v 2)) (.mul 101 (.v 6)))
private noncomputable def fz72:FQC.R:=.le (.sub (.mul 135 (.v 2)) (.mul 101 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 15 (.v 0)) (.mul 96 (.v 1))) (.mul 66 (.v 5))) (.mul 110 (.v 3))) (.mul 40 (.v 4))) (.mul 11 (.v 7))) (.mul 91 (.v 9)))
private noncomputable def fz73:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 126 (.v 0)) (.mul 821 (.v 1))) (.mul 558 (.v 5))) (.mul 946 (.v 3))) (.mul 338 (.v 4))) (.mul 93 (.add (.v 7) (.v 8)))) (.sub (.mul 1146 (.v 2)) (.mul 873 (.v 6)))
private noncomputable def fz74:FQC.R:=.le (.sub (.mul 1146 (.v 2)) (.mul 873 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 126 (.v 0)) (.mul 821 (.v 1))) (.mul 558 (.v 5))) (.mul 946 (.v 3))) (.mul 338 (.v 4))) (.mul 93 (.v 7)))
private noncomputable def fz75:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 20 (.v 0)) (.mul 131 (.v 1))) (.mul 90 (.v 5))) (.mul 131 (.v 3))) (.mul 55 (.v 4))) (.mul 15 (.add (.v 7) (.v 8)))) (.mul 101 (.v 9))) (.sub (.mul 180 (.v 2)) (.mul 141 (.v 6)))
private noncomputable def fz76:FQC.R:=.le (.sub (.mul 180 (.v 2)) (.mul 141 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 20 (.v 0)) (.mul 131 (.v 1))) (.mul 90 (.v 5))) (.mul 131 (.v 3))) (.mul 55 (.v 4))) (.mul 15 (.v 7))) (.mul 101 (.v 9)))
private noncomputable def fz77:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 35 (.v 0)) (.mul 228 (.v 1))) (.mul 156 (.v 5))) (.mul 249 (.v 3))) (.mul 96 (.v 4))) (.mul 26 (.add (.v 7) (.v 8)))) (.sub (.mul 319 (.v 2)) (.mul 219 (.v 6)))
private noncomputable def fz78:FQC.R:=.le (.sub (.mul 319 (.v 2)) (.mul 219 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 35 (.v 0)) (.mul 228 (.v 1))) (.mul 156 (.v 5))) (.mul 249 (.v 3))) (.mul 96 (.v 4))) (.mul 26 (.v 7)))
private noncomputable def fz79:FQC.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 16 (.v 0)) (.mul 105 (.v 1))) (.mul 72 (.v 5))) (.mul 105 (.v 3))) (.mul 44 (.v 4))) (.mul 12 (.add (.v 7) (.v 8)))) (.mul 90 (.v 9))) (.sub (.mul 152 (.v 2)) (.mul 16 (.v 6)))
private noncomputable def fz80:FQC.R:=.le (.sub (.mul 152 (.v 2)) (.mul 16 (.v 6))) (.add (.add (.add (.sub (.sub (.add (.mul 16 (.v 0)) (.mul 105 (.v 1))) (.mul 72 (.v 5))) (.mul 105 (.v 3))) (.mul 44 (.v 4))) (.mul 12 (.v 7))) (.mul 90 (.v 9)))
private noncomputable def fz81:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 23 (.v 0)) (.mul 149 (.v 1))) (.mul 102 (.v 5))) (.mul 172 (.v 3))) (.mul 62 (.v 4))) (.mul 17 (.add (.v 7) (.v 8)))) (.sub (.mul 208 (.v 2)) (.mul 23 (.v 6)))
private noncomputable def fz82:FQC.R:=.le (.sub (.mul 208 (.v 2)) (.mul 23 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 23 (.v 0)) (.mul 149 (.v 1))) (.mul 102 (.v 5))) (.mul 172 (.v 3))) (.mul 62 (.v 4))) (.mul 17 (.v 7)))
private noncomputable def fz83:FQC.R:=.lt (.add (.add (.sub (.sub (.add (.mul 50 (.v 0)) (.mul 324 (.v 1))) (.mul 222 (.v 5))) (.mul 374 (.v 3))) (.mul 137 (.v 4))) (.mul 37 (.add (.v 7) (.v 8)))) (.sub (.mul 453 (.v 2)) (.mul 50 (.v 6)))
private noncomputable def fz84:FQC.R:=.le (.sub (.mul 453 (.v 2)) (.mul 50 (.v 6))) (.add (.add (.sub (.sub (.add (.mul 50 (.v 0)) (.mul 324 (.v 1))) (.mul 222 (.v 5))) (.mul 374 (.v 3))) (.mul 137 (.v 4))) (.mul 37 (.v 7)))
private noncomputable def fz85:FQC.R:=.lt (.sub (.mul 2 (.v 3)) (.sub (.v 0) (.v 1))) (.add (.sub (.mul 4 (.v 4)) (.mul 3 (.v 2))) (.v 5))
private noncomputable def fz86:FQC.R:=.le (.add (.sub (.mul 4 (.v 4)) (.mul 3 (.v 2))) (.v 5)) (.v 6)
private noncomputable def fz87:FQC.R:=.eq (.v 6) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def fz88:FQC.R:=.eq (.v 7) (.mul 2 (.v 3))
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1],[1,(-1)]⟩,⟨[fz2,fz1],[1,1]⟩,⟨[fz3,fz4],[1,(-1)]⟩,⟨[fz5,fz4],[1,1]⟩,⟨[fz6,fz7],[1,(-1)]⟩,⟨[fz8,fz7],[1,1]⟩]
private theorem fzk0:FQC.allOk 2 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz9,fz10],[1,1]⟩,⟨[fz11,fz10],[1,(-1)]⟩,⟨[fz17,fz18,fz10],[1,4,1]⟩,⟨[fz19,fz18,fz10],[1,(-4),(-1)]⟩,⟨[fz17,fz10,fz18],[1,1,4]⟩,⟨[fz19,fz10,fz18],[1,(-1),(-4)]⟩,⟨[fz17,fz18,fz10],[1,4,1]⟩,⟨[fz19,fz18,fz10],[1,(-4),(-1)]⟩]
private theorem fzk1:FQC.allOk 5 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz12,fz13],[1,1]⟩,⟨[fz23,fz24,fz25,fz26,fz27,fz28,fz29,fz30,fz31,fz32,fz33],[1,53,17,11,8,42,122,79,6,22,9]⟩,⟨[fz57,fz58,fz45],[1,1,2]⟩,⟨[fz63,fz64,fz45],[1,1,2]⟩,⟨[fz65,fz66,fz45],[1,1,42]⟩,⟨[fz69,fz70,fz45],[1,1,42]⟩,⟨[fz71,fz72,fz45],[1,1,11]⟩,⟨[fz75,fz76,fz45],[1,1,15]⟩,⟨[fz79,fz80,fz45],[1,1,12]⟩]
private theorem fzk2:FQC.allOk 10 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz14,fz15],[4,(-1)]⟩,⟨[fz16,fz15],[4,1]⟩,⟨[fz14,fz15],[4,(-1)]⟩,⟨[fz16,fz15],[4,1]⟩]
private theorem fzk3:FQC.allOk 4 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz20,fz21,fz22],[1,1,10]⟩]
private theorem fzk4:FQC.allOk 11 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz34,fz35,fz36,fz37,fz38,fz39,fz32,fz40,fz41,fz26,fz42,fz43,fz44,fz45,fz46,fz47,fz28,fz48],[10,(-259),49,138,220,60,0,420,96,199,(-334),0,0,96,0,238,0,90]⟩,⟨[fz34,fz35,fz49,fz33,fz37,fz38,fz32,fz40,fz41,fz26,fz42,fz43,fz44,fz45,fz46,fz50,fz47,fz28,fz48],[5,(-56),98,30,69,110,0,210,48,56,(-167),0,0,48,0,0,119,0,45]⟩,⟨[fz34,fz35,fz51,fz37,fz38,fz39,fz32,fz40,fz41,fz26,fz42,fz43,fz44,fz45,fz46,fz50,fz47,fz28,fz48],[5,(-50),40,0,110,30,0,182,0,20,(-103),0,0,112,73,14,103,0,45]⟩,⟨[fz34,fz52,fz53,fz54,fz37,fz38,fz39,fz32,fz40,fz41,fz26,fz42,fz43,fz44,fz45,fz46,fz50,fz47,fz28,fz48],[15,0,11,235,60,0,90,0,562,0,512,(-373),0,0,272,143,34,373,0,135]⟩]
private theorem fzk5:FQC.allOk 12 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz55,fz56,fz45],[1,1,1]⟩,⟨[fz59,fz60,fz45],[1,1,7]⟩,⟨[fz61,fz62,fz45],[1,1,2]⟩,⟨[fz67,fz68,fz45],[1,1,2]⟩,⟨[fz73,fz74,fz45],[1,1,93]⟩,⟨[fz77,fz78,fz45],[1,1,26]⟩,⟨[fz81,fz82,fz45],[1,1,17]⟩,⟨[fz83,fz84,fz45],[1,1,37]⟩]
private theorem fzk6:FQC.allOk 9 fzc6=true:=by decide +kernel
@[reducible] private noncomputable def fzc7:List FQC.C:=[⟨[fz85,fz86,fz87,fz88],[1,1,1,1]⟩]
private theorem fzk7:FQC.allOk 8 fzc7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68WallLaw67
set_option linter.all false

section UnitGroupOfHasseCap41
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6407NativePlace B6407TerminalResultant B6407Table4Common
theorem hasse_h_simple_pole {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q)
  (Rn:hasseR J E P Q≠0) (hj0:J.rootMultiplicity x=0)
  (hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ) = -1) :
  let b:ℤ:=(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)
  (-1:ℤ)≤ord x (hasseR J E P Q) - |b|:=by
 have hp0:P.rootMultiplicity x=0:=by
  by_contra h
  have dp:Polynomial.X-Polynomial.C x∣P:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Pn]
   omega
  have dq:Polynomial.X-Polynomial.C x∣Q:=by
   rw[← pow_one (Polynomial.X-Polynomial.C x),← le_rootMultiplicity_iff Qn]
   omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' dp dq)
 have hnum:=(hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
 dsimp only
 unfold hasseR
 rw[← map_mul,ord_fraction x hnum (mul_ne_zero Jn Pn),
  rootMultiplicity_mul (mul_ne_zero Jn Pn),hb,hj0,hp0]
 norm_num<;>omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem hasseD_degree_cap41 (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=hasseD_pow_locator_identity M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   (E^ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (E^ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*E.natDegree+source.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left (natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i E)^ℓ*source).natDegree
    ≤ ((hasseDeriv i E)^ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i E).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*E.natDegree+source.natDegree:=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le i E)) _
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=hasseDeriv_linearized_natDegree_le_zero M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤ℓ*E.natDegree+source.natDegree:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  have hden:ℓ*E.natDegree≤source.natDegree:=by rw[hℓ,mul_assoc];exact lower
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2^j*(hasseD i J E).natDegree)=4*2^j*(hasseD i J E).natDegree:=by ring
 rw[←hl1,mul_assoc] at htot
 exact htot
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem second_ratio_hasseD_cap41 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=subDomPoly_linearized_and_coeff1 21 le_rfl
  rw[subDomPoly_21] at h
  exact h
 have hcap:=hasseD_degree_cap41 Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,← sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
end
end UnitGroupOfHasseCap41

section UnitGroupOfAlphaWallGlobal6435
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private theorem cost_zero (H b L h z t:ℤ)
  (hH:16≤H) (hz:0≤z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL : -H≤L) (hL0:b%2=0 → 0≤L)
  (hh : -2≤h) (hh4:4∣b → 0≤h) (hp:b = -1 → -1≤h) :
  (0≤t ∧ -104*t≤6*L+10*(H*h)) ∨
   (4*t ≤ -H∧64*t≤6*L+10*(H*h)+10*z):=by
 obtain ⟨s,hs⟩:=hd
 let u:=b-4*s
 have htu:4*t=H*u:=by unfold u; linarith only[hs,hb]
 have hX : -2*H≤H*h:=by nlinarith only[hh,hH]
 rcases lt_trichotomy u 0 with hn|hn|hn
 ·have ht:4*t ≤ -H:=by nlinarith only[htu,hn,hH]
  refine Or.inr ⟨ht, ?_⟩
  by_cases h2:u ≤ -2
  ·have h2':4*t ≤ -2*H:=by nlinarith only[htu,h2,hH]
   omega
  have hu:u = -1:=by omega
  by_cases zz:z=0
  ·have sz:s=0:=by
    have hHs:H*s=0:=by omega
    exact (mul_eq_zero.mp hHs).resolve_left (by omega)
   have h1:=hp (by unfold u at hu; omega)
   have : -H≤H*h:=by nlinarith only[hH,h1]
   omega
  have:H≤z:=Int.le_of_dvd (by omega) ⟨s,hs⟩
  omega
 ·have ht:t=0:=by rw[hn,mul_zero] at htu; omega
  have hd:4∣b:=⟨s,by unfold u at hn; omega⟩
  have xl:0≤H*h:=mul_nonneg (by omega) (hh4 hd)
  have:=hL0 (by omega)
  left
  omega
 ·have:H≤4*t:=by nlinarith only[htu,hn,hH]
  left
  omega
private theorem cost_main (H b L h t:ℤ)
  (hH:16≤H) (hb:H*b=4*t)
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → -1≤h)
  (hh1:0<b → b%4=1 → 0≤h) :
  4*t≤3*H∨(4*t=4*H∧0≤L ∧ -H≤H*h) ∨
   (4*t=5*H∧0≤H*h)∨(4*t=6*H∧0≤L)∨7*H≤4*t:=by
 have hs:b≤3∨b=4∨b=5∨b=6∨7≤b:=by omega
 rcases hs with hb'|rfl|rfl|rfl|hb'
 ·exact Or.inl (by nlinarith only[hH,hb,hb'])
 ·exact Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 1 ⟨ζ,hb,trivial⟩),hL0 (by decide),
   by nlinarith only[hH,hh4 (by decide)]⟩)
 ·exact Or.inr (Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 2 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 3 ⟨ζ,hb,trivial⟩),
   mul_nonneg (by omega) (hh1 (by decide) (by decide))⟩))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 4 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f2 ProximityPrize.SubmissionBinaryLower.fzk0 5 ⟨ζ,hb,trivial⟩),hL0 (by decide)⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (by nlinarith only[hH,hb,hb']))))
private theorem cost_charge (H G c:ℤ) (hh:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:G=H∨2*H≤G)
  (h2:2*H≤G → 2*G≤3*c) :
  G=H∨(G=2*H∧c=G)∨(3*H≤G∧2*G≤3*c):=by
 rcases hg with hh'|hh'
 ·left; exact hh'
 right
 obtain ⟨s,hs⟩:=hd
 have h2s:2 ≤ s:=by
  by_contra! hs'
  nlinarith only[hh,hs,hh',hs']
 rcases eq_or_lt_of_le h2s with h|h
 ·have hq:G/H=2:=by rw[hs,← h,Int.mul_ediv_cancel_left _ (by omega)]
  rw[hq] at hc
  norm_num at hc
  exact Or.inl ⟨by rw[hs,← h,mul_comm],hc⟩
 exact Or.inr ⟨by nlinarith only[hh,hs,h],h2 hh'⟩
theorem local_wall1_I_6435 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  (G=0 → b = -1 → -1≤h) →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h)) →
  260*v-260*δ≤104*K+95*r-57*w-54*G-38*e+15*c+6*Λ+10*(H*h)+10*n.secondDenominator:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp hnear
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,_⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   omega
  exact (wall1_caseB_lt pr hgp (by omega)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; omega
  omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by omega,hi',by omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·omega
    rw[h']; exact he1 h h',
   by unfold r e; omega⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,_,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q ⊢
  have h:=q.zero n.secondDenominator hz hw hn hv3
   (cost_zero H b Λ h _ _ hH hz hzdiv (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 1 ⟨ζ,hb,trivial⟩)) hL hL0 hh (hh0 h0) (hp h0))
  unfold cost6435 at h
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 0 ⟨ζ,h,trivial⟩
 have gp:0<G:=by omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>omega
 have hgh:H≤G:=by omega
 have hm:=cost_charge H G c hH hGdiv hc hg (fun h => (hG2 h).1)
 have hcost:0 ≤ cost6435 K r w e v δ G c Λ (H*h):=by
  by_cases hcG:n.secondNumerator≤n.crossPolynomial
  ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
   exact q.far hgh hw (Or.inl h2g)
  obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (by omega)
  by_cases hLf:0<n.leading+2*G-w-r
  ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4⟩:=hnear gp hLf hLs
   have hkw:K=r-w:=by rw[hb0,zz] at hb; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 0 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 1 ⟨ζ,hb,trivial⟩)
   have h3w:3*w≤2*r+3*δ-4*v:=by
    rcases hv with h|h
    ·by_cases hgt:2*w>r+2*δ
     ·linarith only[hshift hgt,hθ,hkw,h]
     linarith only[hgt,hkw,hK,hi',h]
    have:=(hv1 h).2.2.1
    linarith only[this,h,hkw,hi']
   refine q.near (by omega) (hg.imp_right (fun h => ⟨h,(hG2 h).1⟩)) hkw h3w hv3
    (hL0 (by rw[hb0]; decide)) (by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]) ?_
   refine ⟨H*ν,?_,?_,?_,?_,?_⟩
   ·have:=pr.first_denominator_nonneg
    have:=pr.source_lower
    rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
    ·rw[h.1] at hMin
     exact Or.inl hMin
    rw[h.1] at hMin
    right
    linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
   ·have h:ν-1≤ν-ν%2:=by omega
    nlinarith only[h,hH,hΛ]
   ·nlinarith only[hx,hH]
   ·intro h
    have h3:3≤ν:=by nlinarith only[h,hH]
    have h2:2≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h2]
    ·nlinarith only[hH,h3,hx]
   ·intro h
    have h4:4≤ν:=by nlinarith only[h,hH]
    have h4':4≤ν-ν%2:=by omega
    constructor
    ·nlinarith only[hH,hΛ,h4']
    ·nlinarith only[hH,hx4 h4]
  by_cases hw:w ≤ r
  ·refine q.far hgh hw (Or.inr ⟨by omega,?_⟩)
   by_cases gt:2*w>r+2*δ
   ·exact Or.inl (by linarith only[hshift gt,hθ])
   exact Or.inr (by omega)
  obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by omega) (by omega)
  rcases hcase with ⟨hwr,_,h2r,h2K,h5,hodd⟩|bad
  ·exact q.main hm (by omega) hwr h2r h2K h5 hodd (fun eq =>
    cost_main H b Λ h (K-r+w) hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 2 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 3 ⟨ζ,zz,hb,trivial⟩)) hL0 hh4 (hh1 eq))
  have:=bad.2.2.2.2.2.1
  omega
 unfold cost6435 at hcost
 exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f11 ProximityPrize.SubmissionBinaryLower.fzk4 0 ⟨ζ,hcost,hz,trivial⟩
end
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
def Wall1PoleRow6435 (degR zDen degK degU degY nLow nThree:ℚ):Prop :=
 4*(111*524288-57*degR+66*zDen-52*degK-95*degU-260*nLow+260*nThree)+127*degY≤0
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_wall1_pole_global_6435
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<510261)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root ^ (2 ^ (j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1PoleRow6435 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => hdr (by
  rw[hz,← map_zero (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz => hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),rationalDerivative_algebraMap,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,_⟩:=ratModel_root_relations root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let sites:Finset L :=
  terminalSupport zV ∪
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D))
 have hsub_z:terminalSupport zV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_log:terminalSupport log ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_R:terminalSupport Rexpr ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_root:terminalSupport root ⊆ sites:=by intro x hx; simp[sites,hx]
 have hsub_th:alphaThreeSites D ⊆ sites:=by intro x hx; simp[sites,hx]
 have hHpos:(0:ℤ)<H:=by dsimp only[H]; positivity
 have hpoint:∀ x∈sites,
   260*alphaThreeCredit D x-260*squarePolarAllowance D x ≤
    104*ord x kV+95*(2*ord x dV+ord x yV) -
    57*(ord x gV-ord x rV)-54*ord x gV-38*ord x yV +
    15*terminalDerivativeCharge j J x+6*(H*ord x log) +
    10*(H*(ord x Rexpr - |ord x root|))+10*ord x zV:=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=hasse_log_local_bounds x hPn hQn hcopPQ hWn
  have hΛ_lo : -H≤H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1; nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0 → 0≤H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only[h2,hHpos]
  have hh_lo : -2≤ord x Rexpr - |ord x root|:=by
   rw[hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),extended_polynomial_order]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0 → 4∣ord x root →
    0≤ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0 → ord x root = -1 →
    -1≤ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hb ⊢
   exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root → -1≤ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H → 0<ord x root →
    ord x root % 4=1 → 0≤ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0∧∃ ν:ℤ,0<ν ∧
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)≤H*ν ∧
     H*(ν-ν % 2)≤H*ord x log∧ν-2≤ord x Rexpr - |ord x root| ∧
     (4≤ν → 3≤ord x Rexpr - |ord x root|):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    rcases pr.coprime_second with h' | h'<;>omega
   obtain ⟨hb0,hνpos,hHν⟩ :=
    wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=hasse_log_near_even x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← hord_root x]; exact hb0
    exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
  exact local_wall1_I_6435 pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x)
   hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole hnear
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
  terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
  terminal_sum_degree yV sites hsub_y,terminal_sum_degree log sites hsub_log] at hsum
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 have hR_cap:=native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log ≤ -1:=terminal_log_degree rn hdr
 have hlog_le0:H*spatialDegree log≤0:=by nlinarith only[hlog_deg,hHpos]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) ≤
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[spatialDegree_extend _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hInt :
   444*524288-228*spatialDegree R+264*(B.den.natDegree:ℤ) ≤
    208*spatialDegree (nativeDeterminantValue p q r) +
    380*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    127*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    1040*((D.n0+D.n1:ℕ):ℤ)-1040*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR,hdZ] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hsum_R_mul,hlog_le0,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold Wall1PoleRow6435
 push_cast
 linarith only[hQ]
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfAlphaWallGlobal6435

section UnitWallLaw67
section EarlierProof
section
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
structure WallPoint6434 (K r w e v i a H G:ℤ):Prop where
 hH:16≤H
 ha:0≤a
 hi:0 ≤ i∧i≤1
 hv:0≤v∧v+i≤1
 he:0≤e∧e≤1
 hr:0 ≤ r
 hp:(r-e) % 2=0
 hK : -i≤K
 hshift:2*w-r-6*i≤4*K
 hv1:v=1 → w+4≤2*K∧a=1∧1 ≤ r
 hm:4∣K-r+w
 hG:0=G∨H≤G
variable {K r w e v i a H G L c:ℤ}

def wallFee63 (H G e:ℤ):ℤ:=if H=64 then (if 0<G then e else 0) else 0
def wallPrice63 (H K r _w G e c L i v:ℤ):Prop :=
 79*v-51*i≤8*K+53*r-36*G-42*e+22*c+6*L+9*wallFee63 H G e
private lemma fee63nonneg (H G e:ℤ) (n:0≤e) : 0≤wallFee63 H G e:=by
 unfold wallFee63
 split_ifs <;> omega
theorem WallPoint6434.zero63 (q:WallPoint6434 K r w e v i a H 0)
  (wi:w ≤ r+i) (ei:i=1 → e=0)
  (neg:w<0 → -w≤K)
  (vh:v=1 → 2 ≤ r∧w≤0∧(w<0 → 1-w≤K))
  (cost : -4*(K-r+w)≤3*L∨4*(K-r+w)≤L ∨ -c≤L) :
  0 ≤ c → wallPrice63 H K r w 0 e c L i v:=by
 intro hc
 have nf:=fee63nonneg H 0 e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 by_cases vv:v=1
 ·obtain ⟨r2,wn,wk⟩:=vh vv
  have st:=(hv1 vv).1
  rcases cost with h|h|h <;> by_cases hw:w<0 <;> omega
 have vz:v=0:=by omega
 by_cases hw:w<0 <;> rcases cost with h|h|h <;>
  first | omega | by_cases ix:i=1<;>by_cases ex:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.far63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w) (hg:H≤G) (hr:G ≤ r) (hc:0≤c)
  (hl : -H≤L) (hh:2*G≤w+r∨2*G-i≤r) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 1 ⟨ζ,hr,hg,hH,hK,he.2,hi.1,hv.2,hl,hc,nf,trivial⟩
theorem WallPoint6434.near63 (q:WallPoint6434 K r w e v i a H G)
  (hd:16∣H) (so:4*v-3*i≤2*K-w) (sv:v=1 → e=1)
  (pos:H≤G)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (kr:K=r-w) (hvr:v=1 → 2 ≤ r)
  (l0:0≤L) (l1:G=H → 2*H≤L)
  (l2:4*(2*G-w-r)≤L+H∨4*G-2*(r+i)≤L+H)
  (l3:G=H → 4*(2*G-w-r)≤3*H∨4*G-2*(r+i)≤3*H∨6*H≤L)
  (hb:32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have re:e≤r:=by omega
 have link:4*v≤2*r:=by by_cases vv:v=1<;>omega
 rcases casesG with h|h
 ·have u:=l1 h
  rcases l3 h with a1|a1|a1 <;>
   first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,u,link,so,nf] |
     by_cases vv:v=1<;> by_cases ee:e=1<;> by_cases rr:r=1<;> omega
 obtain ⟨cc,cc'⟩:=hc2 h
 rcases l2 with a1|a1 <;>
  first | linarith only[kr,h,a1,hH,re,hi.1,hi.2,hv.1,hv.2,he.1,he.2,hc,l0,cc,cc',link,so,nf] |
    by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases rr:r=1<;>omega
theorem WallPoint6434.main63 (q:WallPoint6434 K r w e v i a H G)
  (so:4*v-3*i≤2*K-w)
  (size:H=16∨H=32∨H=64∨128≤H) (hd:16∣H)
  (hc:0 ≤ c) (hc2:2*H≤G → 2*G≤3*c∧15*G+12*H≤30*c)
  (casesG:G=H∨2*H≤G)
  (hwr:r<w) (we:w=2*G+a-r)
  (w1:w≤2*r+i-4*v) (w2:w-3*i≤2*K)
  (w5:5*w≤4*G+4*r-2*e+5*i+2) (ei:i=1 → e=1)
  (l0 : -H≤L)
  (g1:G=H → 4*(K-r+w)≤G∨(K-r+w=G∧0≤L) ∨
   4*(K-r+w)=5*G∨2*G≤K-r+w) :
  wallPrice63 H K r w G e c L i v:=by
 have nf:=fee63nonneg H G e q.he.1
 rcases q with ⟨hH,ha,hi,hv,he,hr0,hp,hK,hshift,hv1,hm,_⟩
 unfold wallPrice63
 have va:v≤a:=by by_cases vv:v=1<;>omega
 have hu:v≤1:=by omega
 rcases casesG with h|h
 ·rcases g1 h with a1|a1|a1|a1
  ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f12 ProximityPrize.SubmissionBinaryLower.fzk5 0 ⟨ζ,h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu,nf,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f12 ProximityPrize.SubmissionBinaryLower.fzk5 1 ⟨ζ,h,a1.1,a1.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
  ·have pos:0<G:=by omega
   unfold wallFee63
   rw[if_pos pos]
   rcases size with h16|h32|h64|hbig <;>
    split <;> first | omega | by_cases vv:v=1<;>by_cases ee:e=1<;>by_cases ii:i=1<;> first | omega | by_cases f:r≤11<;>by_cases g:r≤23<;>by_cases k:(r-e)/2≤4<;>omega
  ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f12 ProximityPrize.SubmissionBinaryLower.fzk5 2 ⟨ζ,h,a1,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
 obtain ⟨h2,h4⟩:=hc2 h
 exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f12 ProximityPrize.SubmissionBinaryLower.fzk5 3 ⟨ζ,h2,h4,h,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu,nf,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end EarlierProof

section
set_option maxHeartbeats 18000000
set_option maxRecDepth 7800
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
def fee65 (G e:ℤ):ℤ:=if 0<G then e else 0
def sizes65 (H:ℤ):Prop:=H=16∨H=32∨H=64∨H=128∨H=256∨512≤H
/-- Keep the degree of the source and the common zeros with the
second numerator until the height of the power has been fixed. -/
def wallPrice65 (H K r _w G e c L i v:ℤ):Prop :=
 (H=16 → 12*v-12*i≤2*K+8*r-6*G-6*e+4*c+1*L) ∧
 (H=32 → 25*v-3*i≤3*K+17*r-12*G-13*e+8*c+2*L+7*fee65 G e) ∧
 (H=32 → 144*v-10*i≤10*K+62*r-42*G-68*e+27*c+7*L) ∧
 (H=64 → 40*v-3*i≤3*K+17*r-12*G+5*e+8*c+2*L) ∧
 (H=64 → 24*v-3*i≤3*K+17*r-12*G-20*e+8*c+2*L+25*fee65 G e) ∧
 (H=64 → 512*v-59*i≤59*K+364*r-252*G-423*e+152*c+42*L+381*fee65 G e) ∧
 (H=64 → 26*v-3*i≤3*K+18*r-12*G-21*e+10*c+2*L) ∧
 (H=128 → 511*v-389*i≤57*K+365*r-252*G-422*e+153*c+42*L+506*fee65 G e) ∧
 (H=128 → 135*v-101*i≤15*K+96*r-66*G-110*e+40*c+11*L+91*fee65 G e) ∧
 (H=128 → 1146*v-873*i≤126*K+821*r-558*G-946*e+338*c+93*L) ∧
 (H=256 → 180*v-141*i≤20*K+131*r-90*G-131*e+55*c+15*L+101*fee65 G e) ∧
 (H=256 → 319*v-219*i≤35*K+228*r-156*G-249*e+96*c+26*L) ∧
 (H=512 → 152*v-16*i≤16*K+105*r-72*G-105*e+44*c+12*L+90*fee65 G e) ∧
 (H=512 → 208*v-23*i≤23*K+149*r-102*G-172*e+62*c+17*L) ∧
 (1024≤H → 453*v-50*i≤50*K+324*r-222*G-374*e+137*c+37*L)
theorem wallPrice65.increase {u:ℤ} (q:wallPrice65 H K r w G e c L i v) (hu:0≤u) :
  wallPrice65 H K r w G e c (L+u) i v:=by
 refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 0 ⟨ζ,(q.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 2 ⟨ζ,(q.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 1 ⟨ζ,(q.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 2 ⟨ζ,(q.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 3 ⟨ζ,(q.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 4 ⟨ζ,(q.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 3 ⟨ζ,(q.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 5 ⟨ζ,(q.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 6 ⟨ζ,(q.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 4 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 7 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 5 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f10 ProximityPrize.SubmissionBinaryLower.fzk2 8 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 6 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h),hu,trivial⟩
 ·exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f9 ProximityPrize.SubmissionBinaryLower.fzk6 7 ⟨ζ,(q.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h),hu,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitWallLaw67
end Batch68WallLaw67

section Batch68PackOfFourthMoveCharge47
set_option linter.all false

section UnitAlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39
def Range43 (t H:ℤ):Prop :=
 if t=0 then H=512∨1024≤ H else if t= -512 then H=512 else if t= -1 then 32≤ H else H=t
structure Valid43 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero d H (K-r+w) z L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))≤ yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitAlphaApply43

section UnitGroupOfG45512Two
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def gSpec45:Spec:=⟨-12,0,0,-3,-4,-5,2,9,-12,-12,-9,-6,-3,0,-4,-12,-3,false,9,3⟩
variable {m b ν y z H G L h K r w a i:ℤ}
theorem condense45 (tab:Table45 m z b ν y) (lo:min 0 b≤ν) :
  Table45 m z b (min 0 b) y:=by
 obtain ⟨a,b0,c,d⟩:=tab
 refine ⟨a,b0,fun h => ?_,fun h => by have:=d h; omega⟩
 obtain ⟨l,r,s,t,u,v,w,_⟩:=c h
 exact ⟨l,r,s,t,u,v,w,by omega⟩
theorem gInfo45 (hm:1≤ m) (hb:0≤ b) (hn:0≤ν)
  (p:Table45 m z b ν y):Info gSpec45 m b ν y z:=by
 obtain ⟨_,_,simple,multi⟩:=p
 have rest:2≤ m → -3+3*ν≤ y:=by intro h; have:=multi h; omega
 have floor : -12≤y:=by
  rcases eq_or_lt_of_le hm with h|h
  ·have:=(simple h.symm).1; omega
  ·have:=rest (by omega); omega
 constructor<;>(try simp only[gSpec45])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain ⟨h0,h2,h3,h4,h5,h6,h7,hZ⟩:=simple h
  first | omega | (intro hh; exact ⟨h6 hh,trivial⟩)
def Zero45 (H t L xT yT:ℤ):Prop :=
 (t=0∧0≤ L∧0≤ xT∧0≤ yT)∨(4*t=H ∧ -4*H≤ yT) ∨
 (4*t=2*H ∧ -8*H≤ yT)∨(3*H≤4*t ∧ -12*H≤ yT) ∨
 (4*t≤ -H∧3*(4*t)≤ yT)
theorem zero45 (t:ℤ) (hH:16≤ H) (hz:0≤ z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → 0≤ h)
  (p:Table45 (0/H) (z/H) b (min 0 b) y):Zero45 H t L (H*h) (H*y):=by
 obtain ⟨s,rfl⟩:=hd
 have hn:0≤ s:=by by_contra! h; nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have hv:H*v=4*t:=by unfold v; linarith
 have big:(if v≤0 then 3*v else max (-4*v) (-12))≤y:=by
  by_cases h:s=0
  ·subst s; simpa [v] using (p.1 rfl rfl)
  have h1:=p.2.1 rfl (by omega)
  unfold v
  split<;>omega
 rcases (show v=0∨v=1∨v=2∨3≤ v∨v≤ -1 by omega) with x|x|x|x|x
 ·have hb4:4∣b:=⟨s,by unfold v at x; omega⟩
  have hl:=hL0 (by unfold v at x; omega)
  have hx:=hh4 hb4
  have hy:0≤ y:=by rw[x] at big; norm_num at big; omega
  rw[x,mul_zero] at hv
  exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
 ·have hy : -4≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hv; omega,by nlinarith only[hH,hy]⟩)
 ·have hy : -8≤ y:=by rw[x] at big; norm_num at big; omega
  exact .inr (.inr (.inl ⟨by rw[x] at hv; omega,by nlinarith only[hH,hy]⟩))
 ·have hy : -12≤ y:=by split at big<;>omega
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy]⟩)))
 have hy:3*v≤ y:=by split at big<;>omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,hy,hv]⟩)))
def Far45 (H t yT:ℤ):Prop :=
 (4*t≤0 ∧ -12*H+3*(4*t)≤ yT)∨(4*t=H ∧ -12*H≤ yT) ∨
 (2*H≤4*t∧4*t≤4*H∧3*(4*t)-15*H≤ yT) ∨
 (5*H≤4*t∧4*t≤6*H ∧ -4*H≤ yT)∨(7*H≤4*t ∧ -12*H≤ yT)
theorem far45 {t:ℤ} (hH:16≤ H) (hb:H*b=4*t)
  (hm:1≤ m) (p:Table45 m z b (min 0 b) y):Far45 H t (H*y):=by
 have h : -12+3*min 0 b≤ y∧(2≤ b → b≤4 → 3*b-15≤ y)∧(5≤ b → b≤6 → -4≤ y):=by
  rcases eq_or_lt_of_le hm with h|h
  ·obtain ⟨h0,h2,h3,h4,h5,h6,_,_⟩:=p.2.2.1 h.symm; omega
  have:=p.2.2.2 (by omega); omega
 rcases (show b≤0∨b=1∨(2≤ b∧b≤4)∨(5≤ b∧b≤6)∨7≤ b by omega) with x|x|x|x|x
 ·have hy : -12+3*b≤ y:=by omega
  exact .inl ⟨by nlinarith only[hb,hH,x],by nlinarith only[hH,hy,hb]⟩
 ·have hy : -12≤ y:=by omega
  exact .inr (.inl ⟨by rw[x,mul_one] at hb; omega,by nlinarith only[hH,hy]⟩)
 ·have hy:=h.2.1 x.1 x.2
  exact .inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy,hb]⟩))
 ·have hy:=h.2.2 x.1 x.2
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[hH,hb,x.1],by nlinarith only[hH,hb,x.2],
   by nlinarith only[hH,hy]⟩)))
 have hy : -12≤ y:=by omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[hH,hb,x],by nlinarith only[hH,hy]⟩)))
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.cross_formula
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace Point39
structure Valid45 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  Zero45 H (K-r+w) L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H∨2*H≤ G) → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  Far45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT)∨8*H≤4*(K-r+w)) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
end Point39
theorem Point39.apply45 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (val:Valid45 t gSpec45 P)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S):=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear
 let spec:=gSpec45
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(wall1_caseB_ge pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (wall1_caseB_lt pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f8 ProximityPrize.SubmissionBinaryLower.fzk7 0 ⟨ζ,so,pr.S_eq,pr.det_eq,trivial⟩
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=wall1_caseA_bounds pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zero45 (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (zero_gap43 pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul]; exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm; omega) hw ca py
   (far45 hH (by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 4 ⟨ζ,hb,zz,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 5 ⟨ζ,hb,zz,trivial⟩)) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=wall1_caseB_ge pr gp hcG
  exact far hw (Or.inl h2g)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=wall1_caseB_lt pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 2 ⟨ζ,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f4 ProximityPrize.SubmissionBinaryLower.fzk3 3 ⟨ζ,hb,trivial⟩)
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.source_lower
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.source_lower,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw
 by_cases hw:w ≤ r
 ·exact far hw (Or.inr (by clear * - hLf; omega))
 obtain ⟨_,_,_,_,hcase⟩:=wall1_caseC_dichotomy pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by exact Int.le_antisymm (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 6 ⟨ζ,zz,hb,trivial⟩) (Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f5 ProximityPrize.SubmissionBinaryLower.fzk1 7 ⟨ζ,zz,hb,trivial⟩)
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
  have lp:=gInfo45 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
  intro hq seven
  have bg:7≤ b:=by by_contra! h'; nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht; omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitGroupOfG45512Two

section UnitPackOfFourthMoveCharge47
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure MoveRaw47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop where
 low:kind.lowAllowance=0
 three:kind.threeCredit=0
 middle:n.middle=n.leading+2*d
 det:n.determinant=2*n.leading+4*d
 wr:n.wronskianOrder=n.leading+d
 cross:2*n.crossOrder=n.leading+d
 noG:n.secondNumerator=0
theorem MoveRaw47.paid {d:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (raw:MoveRaw47 d kind n) (pr:TerminalPointRows kind n) :
  n.determinantRoot-2*d=n.leading ∧
  2*n.terminalDenominator+n.finalSource-d=n.leading ∧
  n.secondNumerator-n.firstDirection+d=0∧n.finalSource=0:=by
 obtain ⟨_,_,a,b,c,e,f⟩:=raw
 have a1:=pr.first_factor
 have a2:=pr.first_source_simple
 have a3:=pr.second_factor
 have a4:=pr.second_source_simple
 have a5:=pr.wronskian
 have a6:=pr.cross_formula
 have a7:=pr.w_eq
 have a8:=pr.phi_eq
 have a9:=pr.det_eq
 have a10:=pr.polar_eq
 have a11:=pr.polar_triangle
 have a12:=pr.root_triangle
 have a13:=pr.shift_triangle
 have a14:=pr.D_eq
 omega
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem zero_site47 {x:L} (site:TerminalSiteAt D x .zero):orderOneCredit D x=0:=by
 cases site with
 | zero i hx hi =>
  rw[orderOneCredit,ite_eq_right]
  intro h
  obtain ⟨j,hj,h⟩:=Finset.mem_map.mp h
  have e:j=i:=BinaryIRSProfile.domain.injective
   ((jK).injective (h.trans hx))
  subst j
  have hj:=(Finset.mem_filter.mp hj).2
  omega
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure TShape47 (i a h u y g G e p m K w r:ℤ):Prop where
 low:i=0∨i=1
 lead:0≤ a
 mid : -i≤ h
 first : -i≤ u
 org:y=0∨y=1
 src:e=0∨e=1
 num:0≤ g
 poly:0≤ p
 nonneg:0≤ m
 factor:a+h=2*u+y
 pay:r=u+2*p
 parity:(r-e)%2=0
 wr:m≤2*(u+2*g)
 det:m≤2*K+2*i
 shift:2*w-r≤ max 0 (2*m-(u+2*g))+2*i
 midpay:g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2≤(u-e)/2+2*p
 origin:i=1 → y=(if 0< g then 1 else 0)
 zero:G=0 → i=1 → e=0
 pos:0< G → i=1 → e=1
 cross:0< G → (p< G → g=p)∧(G≤ p → G≤ g)
 triP:min K (u+g+p-w)≤ a+2*G-2*w
 triK:min (a+2*G-2*w) (u+g+p-w)≤ K
 triS:min K (a+2*G-2*w)≤ u+g+p-w
namespace TShape47
variable {i a h u y g G e p m K w r:ℤ} (s:TShape47 i a h u y g G e p m K w r)
include s
theorem basic (gn:0≤ G):0≤ r ∧ -i≤ K∧2*w-r-6*i≤4*K:=by
 have i0:=s.low
 have m0:=s.nonneg
 have d:=s.det
 have b:=s.shift
 have v:=s.wr
 have ur:=s.pay
 have n:=s.num
 have first:=s.first
 have p0:=s.poly
 have e0:=s.src
 have par:=s.parity
 have ge:0≤ r:=by
  rcases eq_or_lt_of_le gn with z|l
  ·have h:=s.zero z.symm
   omega
  by_cases h:p< G
  ·have :=(s.cross l).1 h
   omega
  omega
 omega
theorem atZero (z:G=0) :
  w≤ r+i∧(e=1 → w< r)∧(w<0 → -w≤ K):=by
 have h0:=s.basic z.ge
 have a0:=s.lead
 have b0:=s.mid
 have u0:=s.first
 have p0:=s.poly
 have g0:=s.num
 have i0:=s.low
 have y0:=s.org
 have e0:=s.src
 have o:=s.origin
 have d:=s.zero z
 have m0:=s.nonneg
 have fa:=s.factor
 have ur:=s.pay
 have pe:=s.parity
 have mp:=s.midpay
 have t:=s.triP
 have k:=s.triK
 have sh:=s.shift
 have wr:=s.wr
 have nn:0≤ u:=by omega
 refine ⟨?_,?_,?_⟩
 ·split_ifs at o<;>omega
 ·intro he
  omega
 ·omega
theorem atFar (pos:0< G) (pg:G≤ p):2*G-i≤ r∧w≤ r:=by
 have h0:=s.basic pos.le
 have gg:=(s.cross pos).2 pg
 have i0:=s.low
 have fa:=s.factor
 have mi:=s.mid
 have fs:=s.first
 have yo:=s.org
 have ur:=s.pay
 have t:=s.triP
 omega
theorem atNear (pos:0< G) (pg:p< G) (kw:K=r-w):3*w≤2*r+3*i:=by
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have det:=s.det
 have nn:=s.nonneg
 have i0:=s.low
 omega
theorem atMain (pos:16≤ G) (pg:p< G) (lf:a+2*G-w-r≤0) (rw:r< w) :
  w=2*G+a-r∧w≤2*r+i∧5*w≤4*G+4*r-2*e+5*i+2:=by
 have gg:=(s.cross (by omega)).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have wr:=s.wr
 have tp:=s.triP
 have ts:=s.triS
 have a0:=s.lead
 have i0:=s.low
 have br:=s.basic (by omega)
 have he:=s.mid
 have mp:=s.midpay
 have par:=s.parity
 have eq:w=2*G+a-r:=by omega
 have mw:w-i≤ m:=by omega
 refine ⟨eq,by omega,?_⟩
 have mp4:4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)≤2*r-m+2:=by omega
 omega
end TShape47
end
section
theorem t_s47 (d L i B a b u y wr m K w e:ℤ)
  (l0:0≤L) (l1:L≤1) (i0:0 ≤ i) (i1:i≤1) (bc:0≤B) (bi:B ≤ i)
  (al:4*d+L≤a) (bl:2*d+L≤b+i)
  (ff:a+b=2*u+y) (ya:y≤1) (wy:u≤wr) (wl:i=1 → y=1 → u+2≤wr)
  (pe:(u-3*d+L-e)%2=0) (e0:0≤e) (e1:e≤1)
  (k0:2*d+L≤K+i)
  (km:m+3*d+L+B≤2*K+2*i)
  (ka:min (a-1+max L B) (wr+(b+i+max L B)/2)≤2*K+2*i)
  (qw:4*w≤e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))) :
  B-3*i≤2*(K-2*d)-(w-d+L):=by
 have wu:a+b+i≤2*wr+1:=by omega
 have ak:a-4*d+2*L≤4*(K-2*d)+4*i+1:=by
  clear * - al bl k0 ka wu l0 bc i1
  omega
 have ex:B=1 → K-2*d= -1 → a-4*d+e≤1:=by
  intro b1 k
  have:=min_le_iff.mp ka
  have wr0:3*d-1≤u:=by omega
  have wr1:a>4*d → wr≤3*d:=by omega
  by_cases gt:a>4*d
  ·have uu:u=3*d:=by omega
   omega
  omega
 rcases le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B) with h|h
 ·rw[max_eq_left h] at qw
  clear * - qw ak k0 i1 i0 bc bi e1 l0 l1 ex
  omega
 rw[max_eq_right h] at qw
 clear * - qw ak k0 km bl i1 i0 bc bi e1 l0 l1
 omega
structure TPoint47 (d:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) (B m:ℤ):Prop where
 low:kind.isNode=kind.lowAllowance
 three:kind.threeCredit=0
 b0:0≤B
 bi:B≤kind.lowAllowance
 one:kind=.one → B=1
 pos:1≤d
 a:4*d+d%2≤n.leading
 b:2*d+d%2≤n.middle+kind.lowAllowance
 m0:0 ≤ m
 wr:3*d+d%2≤n.wronskianOrder
 wrm:m+5*d+2*(d%2)≤2*n.wronskianOrder
 det:2*d+d%2≤n.determinantRoot+kind.lowAllowance
 detm:m+3*d+d%2+B≤2*n.determinantRoot+2*kind.lowAllowance
 deta:min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.lowAllowance+max (d%2) B)/2) ≤
  2*n.determinantRoot+2*kind.lowAllowance
 slope:4*(n.secondNumerator-n.firstDirection)≤n.finalSource+
  max (n.leading+3*kind.lowAllowance-max (d%2) B)
   (max (4*m+3*kind.lowAllowance) (2*m+n.leading+2*kind.lowAllowance-n.middle))
 shift:n.shiftedLoss ≤ max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.lowAllowance
 middle:n.firstNumerator-kind.lowAllowance-n.firstDirection+
  min ((d+1)/2) ((n.middle+kind.lowAllowance+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
    ≤ n.crossOrder
namespace TPoint47
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem so (bc:ℤ) (bci:bc≤kind.lowAllowance) (bcz:kind=.zero → bc=0) :
  4*kind.threeCredit-3*kind.lowAllowance+bc ≤
  2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2):=by
 have bi:=raw.bi
 have b0:=raw.b0
 have bo:=raw.one
 have le:bc≤B:=by
  clear * - bi b0 bo bci bcz
  cases kind<;>simp[TerminalSiteKind.lowAllowance] at *<;>omega
 have i0:0≤kind.lowAllowance:=by cases kind<;>decide
 have i1:kind.lowAllowance≤1:=by cases kind<;>decide
 have org:=pr.originY
 have low:=raw.low
 have wf:=pr.wronskian
 have oo:=pr.first_numerator_nonneg
 have sf:=pr.second_factor
 have y:=pr.first_source_simple
 have e:=pr.second_source_simple
 have s:=t_s47 d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  i0 i1 b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
   intro one hy
   have z:=org (by omega)
   split_ifs at z<;>omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
 rw[raw.three]
 omega
end TPoint47
end
namespace TPoint47
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
  (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n)
include raw pr
theorem normalize :
  TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2):=by
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=wall1_basic pr
 have pe:=pr.second_factor
 have org:=pr.first_source_simple
 have ff:=pr.first_factor
 have a:=raw.a
 have b:=raw.b
 have low:=raw.low
 have v:=raw.three
 have ow:=pr.wronskian
 refine ⟨hi,by omega,by omega,by omega,org,pr.second_source_simple,pr.first_numerator_nonneg,
  pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
  fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
 ·have x:=raw.wr
  have y:=raw.wrm
  omega
 ·have x:=raw.det
  have y:=raw.detm
  have z:=raw.b0
  omega
 ·have x:=raw.shift
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=raw.middle
  have y:=pr.cross_formula
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (low.trans i)
  simp[z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
end TPoint47
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def MoveAt48 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers):Prop:=
 (db=0∧dt=0)∨(dt=n.leading∧MoveRaw47 db kind n) ∨
  (db=0∧∃d B m:ℤ,dt=2*d∧TPoint47 d kind n B m)
def ChargeSupport47 (data:A.TerminalData B r) (cut pole:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind →
  TerminalPointRows kind (data.pointNumbers x m) →
  MoveAt48 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
end UnitPackOfFourthMoveCharge47
end Batch68PackOfFourthMoveCharge47
