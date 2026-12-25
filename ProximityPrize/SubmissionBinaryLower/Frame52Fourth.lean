import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 2 (.v 1))) (.mul 7 (.v 2))) (.mul 3 (.v 3))) (.mul 5 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 33 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.v 11)) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def fr1:FQ.R:=.le (.v 7) (.v 13)
private noncomputable def fr2:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr3:FQ.R:=.ge (.v 0) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr4:FQ.R:=.le (.v 1) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr5:FQ.R:=.ge (.v 9) (.k 0)
private noncomputable def fr6:FQ.R:=.ge (.mul 4 (.v 11)) (.add (.sub (.neg (.v 15)) (.k 1)) (.v 13))
private noncomputable def fr7:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 2))) (.mul 5 (.v 3))) (.mul 10 (.v 4))) (.mul 3 (.v 5))) (.mul 3 (.v 6))) (.mul 56 (.v 7))) (.mul 8 (.v 8))) (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fr8:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 16)) (.k 4))
private noncomputable def fr9:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 14)) (.v 3)) (.mul 3 (.v 7)))
private noncomputable def fr10:FQ.R:=.eq (.v 7) (.k 0)
private noncomputable def fr11:FQ.R:=.eq (.v 8) (.k 0)
private noncomputable def fr12:FQ.R:=.ge (.add (.v 0) (.mul 2 (.v 7))) (.k 4)
private noncomputable def fr13:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 16))) (.neg (.k 8))
private noncomputable def fr14:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 14)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def fr15:FQ.R:=.le (.v 15) (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 7))) (.v 13))
private noncomputable def fr16:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr17:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr18:FQ.R:=.eq (.add (.v 0) (.mul 2 (.v 7))) (.k 2)
private noncomputable def fr19:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 17))
private noncomputable def fr20:FQ.R:=.ge (.v 12) (.k 0)
private noncomputable def fr21:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fr22:FQ.R:=.ge (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 0)) (.v 1)) (.mul 10 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.v 5)) (.mul 3 (.v 6))) (.mul 31 (.v 7))) (.mul 3 (.v 12))) (.k 0)
private noncomputable def fr23:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 2))) (.mul 5 (.v 3))) (.mul 7 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 39 (.v 7))) (.mul 12 (.v 8))) (.v 9)) (.mul 3 (.v 11))) (.v 12)) (.k 0)
private noncomputable def fr24:FQ.R:=.eq (.add (.v 0) (.mul 2 (.v 7))) (.k 0)
private noncomputable def fr25:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr26:FQ.R:=.le (.mul 4 (.v 2)) (.sub (.add (.v 15) (.k 1)) (.v 17))
private noncomputable def fr27:FQ.R:=.ge (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 0)) (.mul 12 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 30 (.v 7))) (.mul 2 (.v 12))) (.k 0)
private noncomputable def fr28:FQ.R:=.ge (.v 2) (.k 1)
private noncomputable def fr29:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 14))
private noncomputable def fr30:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fr31:FQ.R:=.ge (.v 3) (.k 0)
private noncomputable def fr32:FQ.R:=.le (.v 6) (.add (.add (.v 4) (.v 14)) (.v 7))
private noncomputable def fr33:FQ.R:=.ge (.add (.add (.v 13) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def fr34:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr35:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 15))
private noncomputable def fr36:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.v 6) (.add (.add (.v 4) (.v 15)) (.v 7))
private noncomputable def fr38:FQ.R:=.ge (.v 0) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr39:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def fr40:FQ.R:=.ge (.add (.add (.v 14) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def fr41:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 14)) (.k 4))
private noncomputable def fr42:FQ.R:=.le (.v 2) (.sub (.neg (.v 9)) (.v 11))
private noncomputable def fr43:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr44:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 16))
private noncomputable def fr45:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr46:FQ.R:=.ge (.add (.add (.v 15) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def fr47:FQ.R:=.ge (.mul 4 (.v 15)) (.sub (.neg (.v 14)) (.k 1))
private noncomputable def fr48:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 13)) (.v 3)) (.mul 3 (.v 7)))
private noncomputable def fr49:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr50:FQ.R:=.ge (.mul 2 (.add (.v 5) (.mul 2 (.v 18)))) (.v 14)
private noncomputable def fr51:FQ.R:=.ge (.add (.add (.v 16) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def fr52:FQ.R:=.ge (.mul 4 (.v 16)) (.sub (.neg (.v 15)) (.k 1))
private noncomputable def fr53:FQ.R:=.le (.v 2) (.sub (.neg (.v 18)) (.v 16))
private noncomputable def fr54:FQ.R:=.le (.sub (.sub (.add (.sub (.v 5) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.neg (.k 8))
private noncomputable def fr55:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr56:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.v 2) (.sub (.neg (.v 16)) (.v 14))
private noncomputable def fr58:FQ.R:=.ge (.mul 2 (.v 11)) (.sub (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 3)))
private noncomputable def fr59:FQ.R:=.ge (.sub (.sub (.add (.sub (.v 5) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.v 6) (.v 3)
private noncomputable def fr61:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.add (.sub (.sub (.mul 2 (.v 17)) (.mul 8 (.v 18))) (.mul 2 (.v 3))) (.v 14)) (.k 2))
private noncomputable def fr62:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fr63:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr64:FQ.R:=.le (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr65:FQ.R:=.ge (.v 9) (.k 1)
private noncomputable def fr66:FQ.R:=.ge (.v 17) (.k 0)
private noncomputable def fr67:FQ.R:=.ge (.v 4) (.k 3)
private noncomputable def fr68:FQ.R:=.ge (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 8)
private noncomputable def fr69:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 13)) (.k 4))
private noncomputable def fr70:FQ.R:=.eq (.v 10) (.add (.v 11) (.v 14))
private noncomputable def fr71:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 14))) (.k 8)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr10,fr11,fr12,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr11,fr12,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr11,fr12,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr17,fr12,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr17,fr12,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr18,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr10,fr11,fr18,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr11,fr18,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr11,fr18,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr17,fr18,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr17,fr18,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr11,fr24,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr11,fr24,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr17,fr24,fr13],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr14,fr6,fr7,fr8,fr15,fr16,fr17,fr24,fr13],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fr0,fr44,fr20,fr45,fr31,fr2,fr38,fr4,fr5,fr46,fr47,fr22,fr7,fr23,fr48,fr49],[12,2,1,2,2,2,6,16,19,12,3,3,3,2,3,12]⟩,⟨[fr0,fr35,fr20,fr2,fr38,fr4,fr39,fr40,fr22,fr57,fr58,fr10,fr11,fr59,fr43],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩,⟨[fr0,fr35,fr20,fr2,fr38,fr4,fr39,fr40,fr22,fr57,fr58,fr16,fr11,fr59,fr43],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩]
private theorem frk0:FQ.allOk 17 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr19,fr1,fr20,fr21,fr3,fr4,fr5,fr6,fr22,fr7,fr23,fr8,fr9,fr10,fr11,fr24,fr25,fr13],[15,5,8,1,5,16,19,25,8,6,2,3,(-30),8,(-12),8,(-10),4,15]⟩,⟨[fr0,fr19,fr1,fr21,fr3,fr4,fr5,fr26,fr6,fr22,fr27,fr8,fr9,fr10,fr11,fr24,fr28,fr13],[4,4,3,1,12,6,8,3,3,2,1,(-8),6,1,16,(-1),4,4]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr3,fr4,fr5,fr14,fr6,fr22,fr27,fr23,fr8,fr15,fr10,fr11,fr13],[6,2,4,2,2,9,8,10,1,2,2,1,2,(-12),2,(-4),0,6]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr31,fr2,fr3,fr4,fr5,fr51,fr26,fr8,fr15,fr10,fr11,fr18,fr59,fr56],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr31,fr2,fr3,fr4,fr5,fr51,fr26,fr8,fr15,fr16,fr11,fr18,fr59,fr56],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩]
private theorem frk1:FQ.allOk 18 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr29,fr20,fr30,fr31,fr32,fr4,fr5,fr33,fr22,fr7,fr23,fr25,fr10,fr11,fr34],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fr0,fr29,fr20,fr30,fr31,fr32,fr4,fr5,fr33,fr22,fr7,fr23,fr25,fr16,fr11,fr34],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fr0,fr29,fr20,fr30,fr31,fr32,fr4,fr5,fr33,fr22,fr7,fr23,fr25,fr16,fr17,fr34],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fr0,fr29,fr20,fr30,fr31,fr2,fr4,fr5,fr33,fr27,fr69,fr10,fr11,fr18,fr54,fr34],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[fr0,fr29,fr20,fr30,fr31,fr2,fr4,fr5,fr33,fr27,fr69,fr16,fr11,fr18,fr54,fr34],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr10,fr11,fr12],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr10,fr11,fr18],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr10,fr11,fr24],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr11,fr12],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr11,fr18],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr11,fr24],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr17,fr12],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr17,fr18],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fr0,fr2,fr38,fr4,fr5,fr39,fr40,fr7,fr70,fr16,fr17,fr24],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩]
private theorem frk2:FQ.allOk 15 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr35,fr20,fr36,fr31,fr2,fr37,fr38,fr4,fr5,fr39,fr40,fr7,fr23,fr41,fr42,fr43],[9,1,5,7,1,1,6,3,14,32,3,24,3,1,6,18,15]⟩,⟨[fr0,fr35,fr20,fr36,fr60,fr38,fr4,fr5,fr39,fr40,fr22,fr7,fr23,fr41,fr71],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩,⟨[fr0,fr35,fr20,fr36,fr60,fr38,fr4,fr5,fr39,fr40,fr22,fr7,fr23,fr70,fr71],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩]
private theorem frk3:FQ.allOk 16 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr50,fr4,fr5,fr51,fr52,fr27,fr8,fr15,fr53,fr10,fr11,fr12,fr54,fr55],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr50,fr4,fr5,fr51,fr52,fr27,fr8,fr15,fr53,fr16,fr11,fr12,fr54,fr55],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr50,fr4,fr5,fr14,fr51,fr52,fr7,fr23,fr8,fr15,fr53,fr16,fr17,fr56],[48,4,1,32,4,28,6,68,68,2,84,1,12,16,(-32),1,24,(-29),(-96),16]⟩,⟨[fr0,fr19,fr1,fr20,fr60,fr4,fr52,fr27,fr8,fr15,fr61,fr10,fr11,fr12,fr62,fr63,fr64,fr59],[12,24,3,4,4,18,3,10,(-12),3,12,(-27),48,30,28,84,48,54]⟩,⟨[fr0,fr19,fr1,fr20,fr60,fr4,fr51,fr52,fr7,fr27,fr8,fr15,fr61,fr10,fr11,fr65,fr64,fr59,fr56],[100,24,3,4,34,178,148,3,30,38,(-40),3,12,(-27),160,90,48,40,60]⟩,⟨[fr0,fr19,fr1,fr66,fr4,fr5,fr51,fr26,fr22,fr8,fr15,fr53,fr61,fr10,fr11,fr12,fr67,fr64,fr55],[156,48,19,123,262,312,448,19,104,(-364),19,500,76,(-171),624,176,268,54,208]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr60,fr4,fr5,fr14,fr51,fr52,fr8,fr15,fr53,fr61,fr10,fr11,fr12,fr68],[16,40,3,32,8,32,20,32,4,156,3,(-16),3,152,16,(-35),64,4,12]⟩,⟨[fr0,fr19,fr1,fr20,fr66,fr2,fr3,fr4,fr52,fr8,fr15,fr53,fr61,fr16,fr11,fr12,fr63,fr64,fr59,fr55],[8,20,13,16,16,16,34,10,13,(-40),13,76,18,(-65),32,46,64,34,40,32]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr3,fr4,fr5,fr14,fr52,fr23,fr8,fr15,fr53,fr61,fr16,fr11,fr12,fr68],[56,28,39,80,12,48,162,62,80,14,39,32,(-56),39,100,8,(-103),(-160),14,18]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr60,fr3,fr4,fr52,fr23,fr8,fr15,fr53,fr61,fr16,fr11,fr65,fr59,fr56],[15,13,18,23,1,6,10,66,17,18,7,(-6),18,48,6,(-36),(-24),11,6,9]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr50,fr4,fr5,fr14,fr51,fr26,fr7,fr23,fr8,fr15,fr53,fr16,fr17,fr56],[43,5,1,31,4,26,6,61,61,2,80,1,10,15,(-30),1,24,(-27),(-88),13]⟩,⟨[fr0,fr19,fr1,fr20,fr21,fr2,fr50,fr3,fr4,fr5,fr51,fr26,fr23,fr8,fr15,fr53,fr16,fr17,fr18,fr56],[10,4,2,14,2,8,3,5,14,14,24,2,6,(-8),2,12,(-10),(-32),1,2]⟩]
private theorem frk4:FQ.allOk 19 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr60,fr4,fr5,fr33,fr7,fr24,fr34],[2,1,3,3,4,1,1,2]⟩]
private theorem frk5:FQ.allOk 14 frc5=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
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
      ·exact FQ.f17 frk0 0 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 1 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 2 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 3 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 4 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 5 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 6 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 7 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 8 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 9 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 10 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 11 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·rcases s85 with s85 | s85
       ·exact FQ.f18 frk1 0 ⟨hc,s0,s4,s6,s10,s20,s23,s24,s29,s31,s32,s35,s36,s37,s47.1,s47.2,s60,s85,s198,trivial⟩
       ·exact FQ.f18 frk1 1 ⟨hc,s0,s4,s10,s20,s23,s24,s27,s29,s31,s33,s36,s37,s47.1,s47.2,s60,s85,s198,trivial⟩
      ·exact FQ.f18 frk1 2 ⟨hc,s0,s4,s6,s10,s20,s23,s24,s25,s29,s31,s33,s35,s36,s37,s47.1,s47.2,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 12 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 13 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQ.f17 frk0 14 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f17 frk0 15 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
   ·rcases s38 with s38 | s38 | s38
    ·rcases s47 with s47 | s47 | s47
     ·exact FQ.f15 frk2 0 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
     ·exact FQ.f15 frk2 1 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
     ·exact FQ.f15 frk2 2 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
    ·exact FQ.f16 frk3 0 ⟨hc,s0,s6,s10,s13,s15,s17,s20,s23,s24,s25,s26,s32,s35,s36,s38,s198,trivial⟩
    ·rcases s37 with s37 | s37
     ·exact FQ.f17 frk0 16 ⟨hc,s0,s6,s10,s13,s15,s20,s23,s24,s26,s28,s31,s32,s35,s37,s198,trivial⟩
     ·rcases s60 with s60 | s60 | s60
      ·rcases s192 with s192 | s192
       ·rcases s47 with s47 | s47 | s47
        ·exact FQ.f19 frk4 0 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47.1,s47.2,s60,s192,s199,trivial⟩
        ·exact FQ.f19 frk4 1 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47.1,s47.2,s60,s192,s199,trivial⟩
        ·exact FQ.f19 frk4 2 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s28,s32,s35,s36,s37,s38,s47.1,s47.2,s198,trivial⟩
       ·rcases s47 with s47 | s47 | s47
        ·rcases s44 with s44 | s44
         ·exact FQ.f17 frk0 17 ⟨hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47.1,s47.2,s192,s198,trivial⟩
         ·rcases s181 with s181 | s181
          ·rcases s111 with s111 | s111
           ·rcases s121 with s121 | s121
            ·exact FQ.f19 frk4 3 ⟨hc,s0,s4,s6,s16,s23,s28,s33,s36,s37,s44,s47.1,s47.2,s60,s111,s121,s181,s192,trivial⟩
            ·exact FQ.f19 frk4 4 ⟨hc,s0,s4,s6,s16,s23,s26,s28,s32,s33,s36,s37,s44,s47.1,s47.2,s121,s181,s192,s198,trivial⟩
           ·exact FQ.f19 frk4 5 ⟨hc,s0,s4,s9,s23,s24,s26,s27,s31,s36,s37,s38,s44,s47.1,s47.2,s60,s111,s181,s199,trivial⟩
          ·exact FQ.f19 frk4 6 ⟨hc,s0,s4,s6,s10,s16,s23,s24,s25,s26,s28,s36,s37,s38,s44,s47.1,s47.2,s60,s181,trivial⟩
        ·rcases s44 with s44 | s44
         ·exact FQ.f17 frk0 18 ⟨hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47.1,s47.2,s192,s198,trivial⟩
         ·rcases s121 with s121 | s121
          ·rcases s181 with s181 | s181
           ·exact FQ.f19 frk4 7 ⟨hc,s0,s4,s6,s9,s15,s20,s23,s28,s36,s37,s38,s44,s47.1,s47.2,s60,s121,s181,s192,s199,trivial⟩
           ·exact FQ.f19 frk4 8 ⟨hc,s0,s4,s6,s10,s15,s20,s23,s24,s25,s28,s35,s36,s37,s38,s44,s47.1,s47.2,s60,s181,trivial⟩
          ·exact FQ.f19 frk4 9 ⟨hc,s0,s4,s6,s10,s15,s16,s20,s23,s28,s35,s36,s37,s38,s44,s47.1,s47.2,s121,s192,s198,trivial⟩
        ·exact FQ.f19 frk4 10 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s27,s32,s35,s36,s37,s38,s47.1,s47.2,s198,trivial⟩
      ·rcases s47 with s47 | s47 | s47
       ·rcases s192 with s192 | s192
        ·exact FQ.f15 frk2 3 ⟨hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47.1,s47.2,s60,s192,s198,trivial⟩
        ·exact FQ.f18 frk1 3 ⟨hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47.1,s47.2,s60,s192,s198,trivial⟩
       ·rcases s192 with s192 | s192
        ·exact FQ.f15 frk2 4 ⟨hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47.1,s47.2,s60,s192,s198,trivial⟩
        ·exact FQ.f18 frk1 4 ⟨hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47.1,s47.2,s60,s192,s198,trivial⟩
       ·exact FQ.f19 frk4 11 ⟨hc,s0,s4,s6,s10,s15,s19,s20,s23,s24,s26,s27,s35,s36,s37,s38,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQ.f14 frk5 0 ⟨hc,s16,s23,s24,s26,s32,s60,s198,trivial⟩
  ·rcases s47 with s47 | s47 | s47
   ·rcases s60 with s60 | s60 | s60
    ·exact FQ.f15 frk2 5 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 6 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 7 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
   ·rcases s60 with s60 | s60 | s60
    ·exact FQ.f15 frk2 8 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 9 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 10 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
   ·rcases s60 with s60 | s60 | s60
    ·exact FQ.f15 frk2 11 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 12 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQ.f15 frk2 13 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
 ·rcases s36 with s36 | s36
  ·exact FQ.f16 frk3 1 ⟨hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199,trivial⟩
  ·exact FQ.f16 frk3 2 ⟨hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199,trivial⟩
