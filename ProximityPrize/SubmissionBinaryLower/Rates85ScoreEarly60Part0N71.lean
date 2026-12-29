import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAob
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def AfT:FQ.R:=.eq xv4 (.k 16)
def AfU:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv6)) (.mul (6) (.k 16))
def AfV:FQ.R:=.le xv7 (.k 13)
def Af9:FQ.R:=.le xv3 (.k 12)
def Aga:FQ.R:=.le (.k 16) xv0
def Age:FQ.R:=.le (.neg (.k 16)) xv10
def Agf:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv11
def Agg:FQ.R:=.le (.mul (-4) (.k 16)) xv12
def Agi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3592193596) (.sub xv0 xv1)) (.mul (3592193596) xv1)) (.mul (-9999999700) xv2)) (.mul (2576237525) xv3)) (.mul (2886862715) (.sub xv4 xv5))) (.mul (-5025968972) xv6)) (.mul (-1015955791) (.sub xv7 xv5))) (.mul (1238394327) xv8)) (.mul (633772968) xv9)) (.mul (112256041) xv10)) (.mul (27322006) xv11)) (.mul (105628828) xv12)) xk0
def Agl:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (27) xv9)) xk0
def Agm:FQ.R:=.le (.mul (-2) (.k 16)) xv9
def AgI:FQ.R:=.eq xv9 (.k 16)
def AgM:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv9) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def AgS:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk6)
def AgZ:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.neg xk2))
def Ag0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (496) xv6)) (.mul (-81) xv9)) (.mul (27) xv10)) xk0
def Ag3:FQ.R:=.le (.k 16) xv9
def Ag4:FQ.R:=.le (.mul (-6) (.k 16)) xv12
def Ag5:FQ.R:=.le (.mul (-4) (.k 16)) xv11
def Ag6:FQ.R:=.le (.mul (-8) (.k 16)) xv11
def Ag7:FQ.R:=.le (.mul (-12) (.k 16)) xv11
def Ahb:FQ.R:=.le (.sub xv9 (.k 16)) xv8
def Ahh:FQ.R:=.le xv9 xv4
def Ahi:FQ.R:=.le (.mul (2) (.k 16)) xv9
def Ahj:FQ.R:=.eq xv8 xv9
def Ahk:FQ.R:=.eq xv9 (.mul (3) (.k 16))
def Ahl:FQ.R:=.le (.mul (2) xv9) (.mul (3) xv8)
def AhS:FQ.R:=.eq xv9 (.mul (2) (.k 16))
def Aim:FQ.R:=.le (.mul (-2) (.k 16)) xv10
def Ain:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv11
def Aip:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv11 (.mul (2) xv9)) xv7) xv4)) xv12
def Air:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv11
def Aiz:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv11) xv4)
def AiA:FQ.R:=.le xv3 xk8
def AiE:FQ.R:=.le (.add xk8 xk1) xv3
def AiF:FQ.R:=.le xk3 xv11
def AiM:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (4) (.k 16))
def Ai0:FQ.R:=.le xv11 xk1
def Ai4:FQ.R:=.eq xv11 xk1
def Ajp:Int:=449024164
def Ajq:Int:=2535091872
def Ajr:Int:=109288024
def Ajs:Int:=422515312
def Ajy:Int:=4953577308
def AjC:Int:=7483627696
def AjD:Int:=14368773264
def AjM:Int:=39999998800
def AkM:Int:=-2576237525
def Alr:Int:=14368774384
def AlX:Int:=327864072
def AlY:Int:=1267545936
def AmB:Int:=3168864840
def AmC:Int:=1748525072
def Anr:Int:=6191971635
def Ans:Int:=561280205
def Ant:Int:=136610030
def Anu:Int:=528144140
def Anv:Int:=3778824576
def Anw:Int:=2576237525
def Anx:Int:=20103875888
def Any:Int:=14860731924
def Anz:Int:=1347072492
def AnA:Int:=7605275616
def Aor:Int:=103876488
def Aos:Int:=5631226136
def Aot:Int:=2558998643
@[reducible] def ApS:List FQ.C:=[⟨[Aga,CN,.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (6) (.k 16)),Cf,.le (.add (.k 13) xk1) xv4,Af9],[8,-4,1,4,4,8]⟩,⟨[An,V1,Fv,.eq (.mul (4) (.add (.sub xv4 xv3) xv2)) (.mul (3) (.k 16)),Ur,.le xv3 (.k 14)],[4,8,-4,1,4,8]⟩,⟨[Aga,CN,.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (5) (.k 16)),Ab,DK,Af9],[12,-6,1,-6,2,10]⟩]
theorem ApT:FQ.allOk 5 ApS=true:=by decide +kernel
@[reducible] def ApU:List FQ.C:=[⟨[An,AV,Av,V4,Ia,HI,.le xv5 (.k 10)],[3,2,3,4,1,1,6]⟩,⟨[AJ,Ao,Bg,V4,HH,.le (.sub xv4 xv0) (.mul (2) xk5),C4],[5,3,3,4,1,6,3]⟩,⟨[An,Fg,Tr,AaF,LO,Px,BT],[2,1,2,1,2,1,2]⟩,⟨[AJ,V1,BM,.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (3) (.k 16)),Bs,C5,.le (.sub xv4 xv0) (.mul (2) xk7)],[10,12,-6,1,-6,2,10]⟩,⟨[AJ,V1,BM,.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (4) (.k 16)),Bs,C5,.le (.sub xv4 xv0) (.mul (2) xk6)],[10,12,-6,1,-6,2,10]⟩]
theorem ApV:FQ.allOk 6 ApU=true:=by decide +kernel
@[reducible] def ApW:List FQ.C:=[⟨[Dt,HB,.eq xv1 (.k 16),.eq (.mul (4) (.add (.sub xv6 xv0) xv5)) (.mul (6) (.k 16)),.le (.sub xv0 xv4) (.mul (2) xk5),Tu,Ad8,AL],[4,12,8,-3,4,4,12,12]⟩,⟨[An,GN,V4,CW,HK,.le (.mul (2) (.add xk5 xk1)) (.sub xv6 xv5),IT,.le xv6 (.k 12)],[3,3,4,3,1,2,3,8]⟩,⟨[An,AV,.le (.sub xv2 xv3) xv2,V5,FP,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv4))) (.add (.mul (3) (.sub xv2 xv1)) xv5),XG,.le xv6 (.k 11)],[3,2,3,4,1,1,3,6]⟩,⟨[An,BX,CQ,CP,AfT,.le (.add (.k 22) xk1) xv6,Af9,AK],[3,3,1,3,2,3,3,2]⟩,⟨[AJ,Ao,Bg,PQ,V6,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv3 xv2)) xv0),Ace,.le (.mul (2) (.add xk0 xk1)) (.sub xv3 xv4)],[5,3,3,3,4,1,6,3]⟩,⟨[AJ,BY,V4,Ep,KD,Ab,A8,Ace],[3,1,2,-1,1,-5,-1,3]⟩,⟨[An,BA,.le (.add xv3 xk1) xv4,.eq xv4 (.sub (.add (.mul (2) xv5) xv6) xv3),SN,Dn,Lv,.le (.mul (2) (.add xk7 xk1)) (.sub xv3 xv2)],[2,2,1,1,2,-2,1,2]⟩,⟨[AJ,Ao,Av,Vd,.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (4) (.k 16)),.le (.sub xv6 xv0) (.mul (2) xk6),.le (.add (.k 19) xk1) xv5,AL],[4,8,2,2,1,4,6,6]⟩,⟨[AJ,Ao,Bg,Aw,By,.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (5) (.k 16)),Ace,.le (.add (.k 21) xk1) xv5],[4,14,6,2,2,1,4,6]⟩]
theorem ApX:FQ.allOk 7 ApW=true:=by decide +kernel
@[reducible] def ApY:List FQ.C:=[⟨[An,BX,CQ,CP,AfT,AfU,AfV,AK],[12,12,4,12,8,-3,12,8]⟩,⟨[An,AV,Av,Aw,Bx,V7,Bu,RI,.le xv4 xk9],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[AJ,Ao,Bg,.le (.add xv1 (.mul (3) xv3)) xv4,V6,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv4 xv2)) xv0),MW,.le (.sub xv7 (.mul (2) xv3)) (.mul (4) xk0),Ace],[10,12,6,6,8,2,9,9,12]⟩,⟨[An,Vq,V4,.eq xv4 (.sub (.add (.mul (2) xv3) xv2) xv5),.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 16)),MW,.le (.sub xv7 (.mul (2) xv1)) (.mul (4) xk0),.le (.add (.k 13) xk1) xv6,.le xv5 (.k 12)],[4,4,8,-4,1,6,6,4,8]⟩,⟨[An,AV,Av,Bc,V6,Bt,.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 16)),AiA,IA],[56,24,8,8,8,-4,-1,20,4]⟩]
theorem ApZ:FQ.allOk 8 ApY=true:=by decide +kernel
@[reducible] def Ap0:List FQ.C:=[⟨[An,Fg,EF,FF,FB,.eq xv6 (.k 16),.eq (.mul (4) (.add (.sub xv8 xv5) xv7)) (.mul (6) (.k 16)),.le (.mul (2) (.add xk5 xk1)) (.sub xv5 xv4),.le xv8 (.k 13),J4],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[AJ,Ao,Av,Aw,V5,H9,HC,RW,Acl,CM],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,V8,Bv,.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (4) (.k 16)),Acl],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Av,CU,V7,Dz,Ds,AiM,.le (.mul (2) (.add xk5 xk1)) (.sub xv8 xv7),Aex],[14,6,2,2,12,6,-6,1,6,16]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,AiM,Acm,MW],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[AJ,Ao,Av,Vd,V7,Fy,AiM,Acm,.le (.sub (.add (.add (.sub (.mul (2) xv8) xv5) xk1) xv0) xv7) (.sub (.add (.mul (3) xv0) xv1) (.mul (2) xv3))],[7,5,2,2,6,-3,1,1,3]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 16)),Acl,Cg],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[An,Ao,Dx,V6,FU,Fx,Rw,X4,Cg,Aex],[14,2,2,12,6,-6,1,6,6,16]⟩]
theorem Ap1:FQ.allOk 9 Ap0=true:=by decide +kernel
@[reducible] def Ap2:List FQ.C:=[⟨[Agl,AA,Agm,An,XJ,AK,AN,CM,.le (.mul (16) (.add (.neg xk2) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))],[1,55,27,400,448,896,48,400,54]⟩,⟨[Agl,AA,Agm,Av,Ae,A0,Zt,XJ,AN,AU],[1,55,27,304,400,400,46,48,48,400]⟩,⟨[Agl,AA,Agm,AP,An,Zt,AK,AN,Dw,BT],[1,55,27,448,400,58,896,48,48,448]⟩,⟨[Agl,AA,Agm,AP,Ae,Am,AK,AN,CM,AgZ],[1,55,27,400,48,448,848,48,400,58]⟩,⟨[Agl,AA,Ay,Ad,Ak,Aa,AB],[1,55,48,48,400,-216,27]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,QX],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,Q7],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,YK],[1,55,27,48,48,400,54]⟩,⟨[Agl,AA,Agm,AP,A3,Ae,Am,AK,AN,AgZ],[1,55,27,400,400,48,48,848,48,58]⟩,⟨[Agl,AA,Agm,A3,Zt,XJ,AK,AN,Bo],[1,55,27,400,46,48,896,48,400]⟩,⟨[Agl,AA,Agm,AP,AM,Zt,XJ,AK,AW],[1,55,27,400,400,46,48,896,352]⟩,⟨[Agl,AA,Agm,An,Zt,Ab,EJ,AN,A9,Bi],[1,55,27,400,58,896,224,48,448,272]⟩,⟨[Agl,AA,Agm,A0,Zt,Ab,AN,A9,G5],[1,55,27,400,58,48,48,448,48]⟩,⟨[AJ,Ao,Bg,Aw,By,.le (.sub xv6 xv7) xv6,.le (.k 16) xv8,.eq xv5 (.sub (.add (.mul (2) xv8) xv6) xv9),.eq (.mul (4) (.add (.sub xv4 xv9) xv5)) (.mul (4) (.k 16)),.le (.sub xv9 xv0) (.mul (2) xk6),.le (.mul (2) (.add xk0 xk1)) (.sub xv6 xv7)],[10,14,6,2,2,6,12,-6,1,10,6]⟩]
theorem Ap3:FQ.allOk 10 Ap2=true:=by decide +kernel
@[reducible] def Ap4:List FQ.C:=[⟨[Agl,AA,Agm,AP,Ao,Af,Zt,AK,AN,.le (.add (.sub xv10 (.mul (2) xv7)) xk1) xv3,.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv10)],[3,165,81,1344,400,400,310,1088,144,1088,544]⟩,⟨[An,BX,CQ,CP,.le (.mul (5) xv6) (.add (.add (.sub (.add (.mul (4) xv4) (.mul (4) xv3)) (.mul (2) xv2)) (.mul (5) xv1)) xk2),AfT,AfU,Wf,.le (.sub xv8 (.mul (2) xv9)) (.mul (4) xk0),.le xv10 (.k 65),Aaz,AfV],[292,292,92,316,80,584,-139,8,40,8,8,236]⟩,⟨[Ag0,AA,Av,Ao,Af,Ah,AgI,Rc,Ap,X3,AN,Adh],[1,55,440,248,248,344,81,-16,27,296,48,344]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,AG],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,QX],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Bp,Ahh,TK],[1,27,416,162,108,32,48,55,254,76,26,130]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,ZT],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,Z6],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,AA,An,Ao,Af,A1,Ah,Bk,AF,AgI,.le (.mul (3) (.k 16)) xv10],[3,165,72,324,324,72,144,76,472,243,81]⟩,⟨[Ag0,AA,Aim,Av,Ao,Af,Ah,AgI,Q9,X7,AiA,AN],[1,55,27,440,248,248,344,81,-16,296,344,48]⟩,⟨[Ag0,AA,Aim,An,AgI,Q9,AK,AiE,TF,AN,PV],[1,55,27,400,81,46,896,400,96,48,48]⟩,⟨[Ag0,AA,Aim,Az,Ao,Af,AgI,Q9,AK,AN,I1],[3,165,81,688,400,400,243,38,1088,144,544]⟩,⟨[Ag0,AA,An,AgI,Ra,Age,AK,TB,AN,AgS,.le xv7 (.k 19)],[1,55,400,81,-54,27,896,496,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AgI,Ra,Age,AK,AN,X7],[3,165,688,400,400,243,38,81,1088,144,544]⟩,⟨[Ag0,AA,AgI,Rc,Ap,Tw,AK,Ab5,AN,Aei,AU],[1,55,81,-54,27,496,896,48,48,400,400]⟩,⟨[Ag0,AA,Az,An,AgI,Rc,Ap,AK,X3,AN,Tv],[1,55,96,400,81,46,27,896,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AO,AgI,Rc,Ap,AK,TB],[3,165,144,400,400,144,243,38,81,1088,544]⟩,⟨[Ag0,AA,Aim,AP,An,Ai,Ah,AS,AgM,AgI,Z8],[3,165,81,768,1264,144,1264,320,176,947,162]⟩,⟨[Ag0,Aim,AP,An,Ai,Ah,AS,AgM,Ahk,Ahl,XC],[3,81,768,1264,144,1264,320,176,837,55,162]⟩]
theorem Ap5:FQ.allOk 11 Ap4=true:=by decide +kernel
@[reducible] def Ap6:List FQ.C:=[⟨[Agl,AA,Agm,A3,.le xv10 (.add xk1 (.sub xv10 xv11)),Ae,XJ,AK,AN,.le xv3 (.sub xv10 (.mul (2) xv7)),.le (.sub xv10 xv11) (.mul (2) xk0),Dw],[1,55,27,616,400,216,232,680,48,400,400,616]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,Age,.le xv11 (.k 16),Air],[3,165,400,800,324,324,144,845,144,76,81,272,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,.le xv11 (.mul (2) (.k 16)),Ap,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,.le xv11 (.mul (3) (.k 16)),V2,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,An,Ag,Ao,Af,Ai,Ahb,Ah,Bk,AF,.le (.sub xv11 (.mul (2) (.k 16))) xv10,Ahi,Air],[3,18,36,324,324,144,165,144,76,382,81,246,81]⟩,⟨[Ag0,AA,Aim,AP,Ao,Af,Ay,Ain,Ag3,Ah,Aiz,Q7],[5,275,135,304,848,848,1392,544,683,544,-544,154]⟩,⟨[Ag0,AA,Aim,Ao,Af,AO,Ag3,Ah,Aiz,Q9,AK,AiE,AiF],[3,165,81,448,448,144,349,144,-296,100,752,152,296]⟩,⟨[Ag0,AA,Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,Ai0],[1,55,400,881,-54,27,896,896,48,48,400,400]⟩,⟨[Ag0,AA,Ag,Ao,Af,AO,Ag3,Ah,Aiz,Ra,Age,AK,AiF],[5,275,304,848,848,240,683,240,-544,154,135,544,544]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Ra,Age,Ai4,AN,X7],[1,55,1296,896,400,881,-54,27,400,48,848]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,X3,AN,Ai0],[1,55,896,400,400,881,-54,27,896,848,48,400]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,AN,MT,Tv],[1,55,48,400,-24,33,52,27,896,48,24,424]⟩,⟨[Ag0,AA,Ao,Af,Ag3,Aiz,Rc,Ap,AK,X3,AN,.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv11) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))],[7,385,1392,1392,809,-688,318,189,1392,1040,336,688]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Rc,Ap,Ab,Ai4,AN,TB],[1,55,448,48,400,881,-54,27,848,400,48,848]⟩,⟨[Ag0,AA,Aim,Az,Ain,Ah,.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv11 xv0)) xv6),Aiz,AS,AgI,Z6,AK],[3,165,81,496,48,48,400,1152,48,947,162,2400]⟩,⟨[Ag0,AA,Aim,An,Ah,Aiz,AS,AgI,Z6,Ab,Ai4,AN],[3,165,81,496,144,352,848,947,162,-848,352,144]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ah,Aiz,AS,AhS,Ahj],[3,81,32,32,32,324,324,48,112,-80,308,-82,-165]⟩,⟨[Ag0,Aim,Ag,Ao,Af,Ay,Ain,Ah,Aiz,Ahk,Ahl,Zk],[15,405,912,2544,2544,4176,1632,720,-1632,-2599,275,462]⟩,⟨[Ag0,Az,Ao,Af,Ain,Ah,Aiz,AS,Ahk,Ahl,Q3,Age],[3,96,300,300,48,48,-48,348,37,55,-12,81]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ahb,Ah,Aiz,AS,ZE],[3,81,32,32,32,324,324,48,83,112,-80,308,82]⟩]
theorem Ap7:FQ.allOk 12 Ap6=true:=by decide +kernel
@[reducible] def Ap8:List FQ.C:=[⟨[Agi,AA,Age,AP,Av,Ao,Af,AB,Ae,Zt,Agf,Agg,AN,Dw],[4,Ajy,Ajp,1694048832,22114630176,10926200480,10926200480,Ajq,18409827056,Aot,Ajr,Ajs,AjC,18409828176]⟩,⟨[Agi,AA,An,Av,AH,AB,Ay,Ad,Ak,Aa,Ap,Aq,Ar],[5,Anr,1400,259691220,437131268,AmB,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,Anu]⟩,⟨[Agi,AA,An,Av,AH,Ay,Ad,Ak,Aa,Ap,Aq,Ag3,Ag4],[5,Anr,1400,259691220,437131268,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,AmB,Anu]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,QX,Ag5,Agg],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AQ,Ay,Ad,Ak,QX,Ag5,Ag3,Ag4],[4,Ajy,Ajp,Ae7,AmC,Aor,Anv,Aos,AjD,AkM,Ajr,Ajq,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,Q7,Ag6,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,YK,Ag7,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,Anw,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,A3,AB,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,AmC,Ajq,Ajr,-2466970329,Ajs,AjM,Anx,AjC,12620248192]⟩,⟨[Agi,AA,Age,An,AB,Am,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,Ajq,AmC,Ajr,-2466970329,Ajs,AjM,Anx,AjC,AjD]⟩,⟨[Agi,AA,Age,AP,An,AB,AM,Zt,Agf,Agg,AK,XJ,AW],[4,Ajy,Ajp,12620248192,Ae7,Ajq,AjD,688091719,Ajr,Ajs,AjM,AjC,6885145568]⟩,⟨[Agi,AA,Age,An,AB,Agf,Rh,Agg,Ab,EJ,AN,A9,Bi],[4,Ajy,Ajp,Alr,Ajq,Ajr,Aot,Ajs,AjM,10926200480,AjC,Anx,18409828176]⟩,⟨[Agi,AA,Age,An,AB,A0,Zt,Agf,Agg,Ab,AN,A9,G5],[4,Ajy,Ajp,Ae7,Ajq,AjD,Aot,Ajr,Ajs,Anv,AjC,Anx,AjC]⟩,⟨[Agi,AA,Age,An,Ai,AM,Ae,A0,Am,Zt,Agf,Ag3,Ag4],[12,Any,Anz,37860747936,6125831776,16325051312,60311627664,26781268480,22450883088,7676995929,AlX,AnA,AlY]⟩,⟨[Agi,AA,Age,An,AB,Ai,AM,Ae,A0,Am,Agf,Zg,.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12],[12,Any,Anz,37860747936,AnA,6125831776,16325051312,60311627664,26781268480,22450883088,AlX,7676995929,AlY]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,Age,.le xv12 (.k 16),Aip],[5,275,304,540,540,1392,544,683,240,308,135,136,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,.le xv12 (.mul (2) (.k 16)),Ap,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,.le xv12 (.mul (3) (.k 16)),V2,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AP,Ao,Af,Ay,Ain,Ahb,Ah,Ac,AF,.le (.sub xv12 (.mul (2) (.k 16))) xv10,Ahi,Aip],[3,180,508,508,828,324,165,324,368,4,81,570,81]⟩,⟨[Ag0,AA,.le xv11 (.add xk1 (.sub xv11 xv12)),Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,.le (.sub xv11 xv12) (.mul (2) xk0)],[1,55,400,400,881,-54,27,896,896,48,48,400,400]⟩]
theorem Ap9:FQ.allOk 13 Ap8=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAob
open ProximityPrize.SubmissionBinaryLower.uAob
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → q12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → q13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7s:MixRules62 .aux 16 ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ 105628828:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hi
  have d:=h.q.hL
  have u3:=h.q.he.2
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t,w0⟩|⟨o,h0,t,w0,j1⟩;linarith only[J,x,y,u5,h.q.hs,h.cz,un,ezr,erz,m,n,e1,w0];linarith only[J,x,y,u5,h.q.hs,un,ezr,erz,m,n,e1,w0,j1]
  ·have mixZ:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩|⟨o,h0,t⟩;linarith only[J,x,d,y,h.q.hr,h.cz,re,un,ezr,erz,m,n,h0];linarith only[J,x,d,y,h.q.hr,re,un,ezr,erz,m,n,h0,t]
  ·have mixZ:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·linarith only[J,x,d,y,h.q.hr,h.cz,re,un,ezr,erz,m,n,h0]
  ·have mixZ:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·linarith only[J,x,d,y,h.q.hr,h.cz,re,un,ezr,erz,m,n,h0]
  ·have mixZ:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t⟩|⟨o,h0,t⟩|⟨o,h0⟩
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·obtain l|l:=h.byR74 1;exact q6 AfG 4 u5 ez kwz m l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.ucJ with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain d0|d0:=h.byT74 0;exact q2 Afy 0 s f0 d0;obtain e0|e0:=step53 w 0;linarith only[J,x,d,y,h.q.hK,h.cz,n,o,t,j,l,s,e0];linarith only[J,x,d,u3,u5,h.b0,h.so,h.cz,ez,m,n,t,s,e0];obtain d0|d0:=ubS (ubj a) (by decide) 0;linarith only[J,x,d,y,h.b0,h.so,h.cz,ay,n,o,t,j,l,s,n0,d0];obtain e0|e0:=step53 w 0;linarith only[J,x,d,y,h.cz,kwz,n,o,t,j,l,s,e0];linarith only[J,x,d,u3,u5,h.b0,h.so,h.cz,ez,m,n,t,s,e0];linarith only[J,x,d,u3,y,h.b0,h.so,h.cz,m,n,t,j,s,n0,t0];linarith only[J,x,d,u3,y,h.b0,h.so,h.cz,m,n,t,j,s,n0,t0];linarith only[J,x,d,u3,y,h.b0,h.so,h.cz,m,n,t,j,s,n0,t0];linarith only[J,x,d,u3,y,h.b0,h.so,h.cz,m,n,t,j,s,n0,t0];linarith only[J,x,d,u3,y,h.b0,h.so,h.cz,m,n,t,j,s,n0,t0];linarith only[J,x,d,u3,y,h.cz,uk,m,n,t,j,l,s]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;linarith only[J,x,d,y,h.cz,n,o,t,j,c1,a1,ve,l];linarith only[J,x,d,y,h.cz,kz,m,n,t,j,a1,ve,g0]
   ·linarith only[J,x,d,y,uv,uk,ez,kz,kwz,m,n,h0,t]
   ·linarith only[J,x,d,y,h.cz,uv,uk,ez,kz,kwz,n,o,h0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hv.2
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=ust mix m
   rcases hf with j|j;linarith only[J,x,d,y,h.b0,h.so,h.cz,uv,uk,cm,hg,ie,n,t,j];linarith only[J,x,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,av,cm,hg,ie,m,n,t,j]
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=uip mix m (by decide)
    rcases hf with l|l;linarith only[J,x,y,h.b0,h.so,h.cz,un,uv,cm,hg,ie,m,n,y0,l];linarith only[J,x,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,av,cm,hg,ie,m,n,y0,l]
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     linarith only[J,x,d,y,h.b0,h.so,h.cz,uv,ie,gr,m,n,o,p0,k0]
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     linarith only[J,x,d,y,h.b0,h.so,h.cz,uv,ie,gr,m,n,j,p0,k0]
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      linarith only[J,x,y,h.b0,h.so,h.cz,un,uv,ie,m,n,j,p0,l,s0]
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      linarith only[J,x,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,av,ie,m,n,j,p0,l,s0]
  ·rcases usu mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;linarith only[J,d,y,h.b0,h.so,h.cz,uv,cm,hg,ie,m,u0,t,c0,j];linarith only[J,d,h.b0,h.so,h.cz,un,av,cm,hg,ie,ef,m,u0,t,c0,j];linarith only[J,x,d,y,h.cz,uv,cm,ie,gr,her,hw,u0,o,t]
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,x,d,y,h.cz,uv,cm,ie,gr,her,hw,m,u0,t]
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,x,d,y,h.cz,uv,cm,ie,gr,her,hw,m,n,t]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.he.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     linarith only[J,n,d,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,hL,wax1,o,l,m]
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     linarith only[J,n,u1,h.b0,h.so,h.cz,un,uv,hg,ie,hk,hL,wax1,o,l,m]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     linarith only[J,n,d,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,wax1,wax3,o,l,l0]
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     linarith only[J,n,u1,h.b0,h.so,h.cz,un,uv,hg,ie,hk,wax1,wax3,o,l,l0]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     linarith only[J,n,d,h.q.ha,h.b0,h.so,h.cz,un,av,hg,ie,hk,wax1,wax3,o,l,l0]
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     obtain s|s:=h.byR74 3
     ·obtain f0|f0:=step53 w 5;linarith only[J,n,u1,h.cz,uv,hg,ie,hk,wax1,wax3,o,l,l0,s,f0];exact q5 AfE 3 u1 h.q.hv.1 h.q.hv.2 hs s f0
     ·obtain f0|f0:=step53 k 2
      ·linarith only[J,n,h.q.hv.1,h.b0,h.so,h.cz,um,ie,hk,g0x0,wax1,wax3,l0,s,f0]
      ·rcases h.vCases with d0|⟨d0,i1,x1,y1,z1,a2⟩
       ·linarith only[J,n,d,x,h.cz,um,hk,g0x0,wax1,wax3,l0,s,f0,d0]
       ·have vr:=hv d0
        linarith only[J,n,x,h.b0,h.so,h.cz,ie,hk,g0x0,wax1,wax3,l0,s,d0,a2]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     linarith only[J,n,x,h.q.hs,h.b0,h.so,h.cz,un,av,ue,ie,hk,lmu,g0x0,wax2,o,k0]
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     linarith only[J,n,d,x,h.b0,h.so,h.cz,ur,ie,hk,rv,g0x0,wax0,wax2,k0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain o|o:=nu2
   ·rcases nu with j|j;linarith only[J,x,h.q.hs,h.b0,h.so,h.cz,un,av,ue,cm,ie,hs,lmu2,g0x0,y2,y,o,j];linarith only[J,x,h.q.hr,h.b0,h.so,h.cz,un,av,cm,ie,hs,rv,lmu2,g0x0,y2,y,o,j]
   ·rcases nu with j|j
    ·linarith only[J,d,h.q.hs,h.b0,h.so,h.cz,un,av,cm,ie,hs,rv,lmu,g0x0,y2,y,o,j]
    ·rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
     ·exact q1 Afw 2 g0x0 l
     ·linarith only[J,x,h.b0,h.so,h.cz,uv,ur,ie,hk,rv,lmu2,g0x0,y2,y,o,j,m]
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases uca nuq2 with f0|⟨f0,n0⟩;linarith only[J,h.q.hv.2,h.b0,h.so,h.cz,um,ie,hk,lmu2,y2,y,o,j,l,m,s,f0];linarith only[J,d,h.q.hr,h.cz,un,uk,ie,hs,y2,y,j,l,m,s,f0,n0]
      ·have vr:=hv s
       rcases uca nuq2 with f0|⟨f0,n0⟩;linarith only[J,h.q.hv.2,h.b0,h.so,h.cz,ie,hk,lmu2,y2,y,o,j,l,m,s,m1,f0];linarith only[J,x,h.b0,h.so,h.cz,ie,hk,y2,y,j,l,m,s,m1,vr,f0,n0]
     ·linarith only[J,x,h.b0,h.so,h.cz,uv,ur,cm,ie,hk,rv,lmu2,y2,y,o,j,m]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u2:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.2
  have u6:=h.q.ha
  have u7:=h.q.hL
  have u9:=high.w5
  have v1:=high.w2
  have v2:=h.q.he.2
  have v3:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 2 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,x⟩:=mixCell
    linarith only[J,u0,u6,h.b0,h.so,h.cz,un,av,hg,ie,hw,m,wax0,wax1,wax2,x]
   ·obtain ⟨o,h0⟩:=mixCell
    linarith only[J,u0,u7,u2,u6,h.b0,h.so,h.cz,un,av,hg,ie,m,wax0,wax1,h0]
   ·obtain ⟨o,h0,x,w0⟩:=mixCell
    linarith only[J,u0,u2,u6,h.b0,h.so,h.cz,un,av,hg,ie,m,wax0,wax1,wax3,w0]
   ·obtain ⟨o,h0,x⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 5;obtain l|l:=step53 k 9;linarith only[u1,u5,u6,h.b0,h.so,hg,m,wax0,l];obtain s|s:=step53 i 0;linarith only[v2,u1,u6,h.b0,hg,la,m,wax0,j,s];linarith only[J,u0,u7,u5,u6,h.cz,av,ie,m,g0x0,wax0,wax2,x,l,s];rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain n|n:=h.byT74 0;exact q2 Afy 0 l f0 n;obtain t|t:=step53 k 10;linarith only[J,u0,u7,u1,h.b0,h.so,h.cz,ie,g0x0,wax0,wax2,x,j,l,t];linarith only[J,u0,u7,u2,u4,h.cz,g0x0,wax0,wax2,x,j,l,s,t];linarith only[J,u0,u7,u2,u4,h.cz,m,g0x0,wax0,wax2,x,j,l,s,f0];linarith only[J,u0,u7,u2,h.b0,h.so,h.cz,hg,ie,m,wax0,wax2,x,l,s,n0];linarith only[J,u0,u7,u4,h.b0,h.so,h.cz,hg,m,wax0,wax2,x,j,l,s,t0];linarith only[J,u0,u7,u4,h.cz,ie,m,g0x0,wax0,wax2,x,j,l,s,r0];linarith only[J,u0,u7,u2,h.b0,h.so,h.cz,um,uv,hg,ie,m,wax0,wax2,x,k0]
   ·obtain ⟨o,h0,x,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·obtain s|s:=h.byT74 0;obtain f0|f0:=step53 p 65;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;obtain t|t:=step53 k 13;linarith only[u1,ie,lm,m,u9,g0x0,wax0,l,s,f0,i1,t];linarith only[J,u0,u2,u4,h.cz,um,m,g0x0,wax0,wax1,wax2,x,j,s,f0,i1,t];obtain n|n:=step53 k 13;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;obtain d|d:=step53 e 0;linarith only[u1,ie,lm,m,g0x0,wax0,n,d];obtain o0|o0:=ubS v3 (by decide) 5;linarith only[v2,u1,u5,av,hg,lm,l,s,o0];linarith only[J,u0,h.cz,um,u9,g0x0,wax0,wax1,wax2,x,j,n,d,o0];obtain t|t:=step53 r 12;linarith only[u1,av,hg,m,wax0,l,s,n,t];linarith only[J,u0,u2,u4,h.cz,um,g0x0,wax0,wax1,wax2,x,j,n,t];rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;obtain n|n:=ubS v3 (by decide) 5;obtain t|t:=step53 r 10;linarith only[u1,u5,u6,hg,ie,lm,t];rcases h.uCases with d|⟨d,o1,l1,s1,w1⟩;obtain o0|o0:=step53 p 82;obtain m0|m0:=step53 k 13;obtain q0|q0:=step53 i 0;linarith only[lm,m,g0x0,wax0,n,t,m0,q0];obtain v0|v0:=ubS (ubj a) (by decide) 0;linarith only[J,u0,h.cz,ay,ie,m,g0x0,wax1,wax2,o,x,j,t,d,q0,v0];linarith only[v2,u1,u5,ya,hg,lm,n,v0];linarith only[J,u0,u4,h.cz,g0x0,wax1,wax2,o,x,j,n,t,d,m0];obtain m0|m0:=step53 k 13;obtain q0|q0:=step53 i 0;linarith only[lm,m,g0x0,wax0,n,t,m0,q0];obtain v0|v0:=ubS (ubj a) (by decide) 0;linarith only[J,u0,h.cz,ay,ie,m,g0x0,wax1,wax2,o,x,j,t,d,q0,v0];linarith only[v2,u1,u5,ya,hg,lm,n,v0];linarith only[J,u0,u4,h.cz,g0x0,wax1,wax2,o,x,j,n,t,d,m0];linarith only[v2,u1,u5,hg,lm,n,l1];rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;obtain d|d:=step53 k 13;linarith only[J,u0,u1,h.cz,ie,u9,g0x0,wax0,wax1,wax2,x,n,t,d];linarith only[J,u0,u2,u4,h.cz,g0x0,wax0,wax1,wax2,x,j,n,t,d];obtain d|d:=step53 p 49;obtain o0|o0:=step53 k 13;obtain m0|m0:=ubS (ubj a) (by decide) 1;linarith only[u1,ay,ie,lm,m,g0x0,wax0,n,o0,m0];obtain q0|q0:=step53 r 12;linarith only[u1,ya,hg,ie,lm,n,m0,q0];linarith only[J,u0,h.cz,um,ie,u9,g0x0,wax0,wax1,wax2,x,j,o0,q0];obtain m0|m0:=step53 r 12;linarith only[hg,m,wax0,d1,o0,m0];linarith only[J,u0,u2,u4,h.cz,um,g0x0,wax0,wax1,wax2,x,j,o0,m0];obtain o0|o0:=step53 k 13;obtain m0|m0:=ubS (ubj a) (by decide) 1;linarith only[u1,ay,ie,lm,m,g0x0,wax0,n,o0,m0];obtain q0|q0:=step53 r 12;linarith only[u1,ya,hg,ie,lm,n,m0,q0];linarith only[J,u0,h.cz,um,ie,u9,g0x0,wax0,wax1,wax2,x,j,o0,q0];obtain m0|m0:=step53 r 12;linarith only[hg,m,wax0,d1,o0,m0];linarith only[J,u0,u2,u4,h.cz,um,g0x0,wax0,wax1,wax2,x,j,o0,m0]
     ·obtain s|s:=ubS v3 (by decide) 5;obtain f0|f0:=step53 r 10;exact q7 AfI 0 u1 u5 u6 hg lm m g0 f0;linarith only[J,u0,u6,h.cz,ut,m,g0x0,wax0,wax1,wax2,x,j,l,k0,s,f0];linarith only[J,u0,u2,u4,h.cz,ut,m,g0x0,wax0,wax1,wax2,x,j,l,g0,s]
     ·obtain s|s:=step53 k 13;exact q8 AfK 4 v2 lm m g0x0 wax0 j g0 s;linarith only[J,u0,u4,u6,h.cz,ut,hg,m,wax0,wax1,wax2,x,j,l,k0,s]
     ·obtain s|s:=ubS (ubj a) (by decide) 0;exact q8 AfK 0 u1 ay ie lm m g0 s;obtain f0|f0:=step53 p 71;obtain n|n:=step53 r 11;linarith only[u1,u5,ya,hg,ie,lm,s,n];obtain t|t:=step53 k 13;obtain d|d:=step53 e 0;linarith only[u1,ie,lm,m,g0x0,wax0,t,d];linarith only[J,u0,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,x,j,l,k0,n,d];linarith only[J,u0,u2,h.cz,ut,ie,m,g0x0,wax0,wax1,wax2,x,j,l,l0,f0,t];obtain n|n:=step53 w 22;exact q6 AfG 3 u2 ya hg m g0 s n;obtain t|t:=step53 r 12;obtain d|d:=step53 e 0;linarith only[u1,ie,lm,m,g0x0,n,t,d];linarith only[J,u0,u5,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,x,j,l,n,d];obtain d|d:=ubS v3 (by decide) 6;linarith only[J,u0,h.cz,ut,u9,g0x0,wax1,wax2,o,x,j,l,k0,t,d];linarith only[J,u0,u2,u4,h.cz,ut,u9,g0x0,wax0,wax1,wax2,x,j,l,d]
     ·obtain s|s:=ubS (ubj a) (by decide) 0;exact q8 AfK 0 u1 ay ie lm m g0 s;obtain f0|f0:=step53 p 71;obtain n|n:=step53 r 11;linarith only[u1,u5,ya,hg,ie,lm,s,n];obtain t|t:=step53 k 13;obtain d|d:=step53 e 0;linarith only[u1,ie,lm,m,g0x0,wax0,t,d];linarith only[J,u0,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,x,j,l,k0,n,d];linarith only[J,u0,u2,h.cz,ut,ie,m,g0x0,wax0,wax1,wax2,x,j,l,l0,f0,t];obtain n|n:=step53 w 22;exact q6 AfG 3 u2 ya hg m g0 s n;obtain t|t:=step53 r 12;obtain d|d:=step53 e 0;linarith only[u1,ie,lm,m,g0x0,n,t,d];linarith only[J,u0,u5,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,x,j,l,n,d];obtain d|d:=ubS v3 (by decide) 6;linarith only[J,u0,h.cz,ut,u9,g0x0,wax1,wax2,o,x,j,l,k0,t,d];linarith only[J,u0,u2,u4,h.cz,ut,u9,g0x0,wax0,wax1,wax2,x,j,l,d]
    ·rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;exact q1 Afw 1 f1 l;obtain s|s:=ubS v3 (by decide) 5;linarith only[v2,u5,hg,m,v1,j,p0,s];linarith only[J,u0,u4,h.cz,ie,m,g0x0,wax0,wax1,wax2,x,j,p0,a1,s];exact q6 AfG 7 v2 u4 v1 j p0 k0;exact q6 AfG 2 ie v1 j p0 g0;exact q6 AfG 2 ie v1 j p0 g0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     linarith only[J,u0,u7,u4,h.cz,uv,av,ie,lm,m,v1,g0x0,wax0,y7,h0]
    ·obtain ⟨o,h0⟩:=mixCell
     linarith only[J,u0,u7,u4,h.cz,uv,av,ie,lm,m,v1,g0x0,wax1,ge8,h0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u7,u2,u1,u6,h.b0,h.so,h.cz,av,ie,m,v1,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u7,u2,u1,u6,h.b0,h.so,h.cz,av,ie,m,v1,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u7,u2,h.b0,h.so,h.cz,un,av,ie,lm,m,v1,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end



section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7t:MixRules62 .skip 16 ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hX
  have u1:=h.q.he.2
  have u3:=h.q.hv.1
  have u5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,i0,u0,e1⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩
  ·linarith only[J,n,un,ezr,erz,m,u0]
  ·linarith only[J,n,t,un,ezr,erz,m]
  ·linarith only[J,n,t,un,ezr,erz,m]
  ·linarith only[J,n,t,un,ezr,erz,m]
  ·obtain o|o:=h.byR74 1
   ·exact q6 AfG 4 u3 ez kwz m o
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.ucJ with ⟨s,r0⟩|⟨s,r0⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;obtain f0|f0:=h.byT74 0;exact q2 Afy 0 l s f0;obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);linarith only[J,n,t,u1,h.q.hK,ez,kwz,j,l,x];linarith only[J,n,t,u5,o,j,l,y,x];obtain x|x:=ubS (ubj a) (by decide) 0;obtain d|d:=step53 e 0;linarith only[J,n,t,h.q.hK,m,o,j,l,d];linarith only[u3,ay,ez,az,y,x,d];obtain d|d:=step53 k 0;obtain o0|o0:=step53 i 0;exact q5 AfE 0 u3 h.b0 h.so y d o0;linarith only[J,n,t,u3,ez,kz,m,o,l,o0];linarith only[J,n,t,u1,u5,m,j,l,y,d];obtain f0|f0:=ubS (ubj a) (by decide) 0;obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);linarith only[J,n,t,u1,ez,kwz,j,l,y,x];linarith only[J,n,t,u5,o,j,l,y,x];linarith only[J,n,t,h.q.hK,ay,ez,o,j,l,r0,f0,y];obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);linarith only[J,n,t,u1,ez,kwz,j,l,y,x];linarith only[J,n,t,u5,o,j,l,y,x];obtain x|x:=step53 k 0;obtain d|d:=step53 i 0;exact q5 AfE 0 u3 h.b0 h.so y x d;linarith only[J,n,t,u3,ez,kz,m,o,l,d];linarith only[J,n,t,u1,u5,m,j,l,y,x];linarith only[J,n,t,u1,h.b0,h.so,m,j,l,r0,s0];linarith only[J,n,t,u1,h.b0,h.so,m,j,l,r0,s0];linarith only[J,n,t,u1,h.b0,h.so,m,j,l,r0,s0];linarith only[J,n,t,u1,h.b0,h.so,m,j,l,r0,s0];linarith only[J,n,t,u1,h.b0,h.so,m,j,l,r0,s0];linarith only[J,n,t,u1,uk,m,o,j,l]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;linarith only[J,n,t,u5,m,j,c1,a1,ve,l];linarith only[J,n,t,kz,m,j,a1,ve,g0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,u0⟩|⟨j,l,u0⟩|⟨j,l⟩;linarith only[J,h.q.hX,h.q.hi,m,h.b0,h.so,uv,cm,ie,gr,her,j];linarith only[J,h.q.hX,h.q.hi,m,h.b0,h.so,uv,cm,ie,gr,her,j];linarith only[J,h.q.hX,h.q.hi,m,h.b0,h.so,uv,cm,ie,ef,gr,her];linarith only[J,h.q.hX,h.q.hi,m,uv,cm,ie,gr,her,hw,j];linarith only[J,h.q.hX,h.q.hi,m,uv,cm,ie,gr,her,hw,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.hc
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;linarith only[J,j,l,h.b0,h.so,un,av,hg,ie,hs,hX,wax0,o];linarith only[J,j,h.q.hi,l,h.b0,h.so,uv,hg,ie,hs,hX,wax0,o];rcases nu with o|o;linarith only[J,j,l,h.b0,h.so,un,av,hg,ie,hs,wax0,wax2,o];linarith only[J,j,h.q.hi,l,h.b0,h.so,uv,hg,ie,hs,wax0,wax2,o];rcases nu with o|o;linarith only[J,j,l,h.b0,h.so,un,av,hg,ie,hs,wax0,wax2,o];linarith only[J,j,h.q.hi,l,h.b0,h.so,uv,hg,ie,hs,wax0,wax2,o];linarith only[J,j,h.q.hi,h.b0,h.so,ur,ie,hs,rv,g0x0,wax1]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with o|o;linarith only[J,h.q.he.2,h.b0,h.so,un,av,cm,ie,hk,rv,xmu,g0x0,o];linarith only[J,h.q.hi,l,h.b0,h.so,uv,cm,ie,hs,rv,xmu,g0x0,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hc
  have x:=h.q.hv.1
  have d:=h.q.he.2
  have u2:=h.q.hi
  have u3:=h.q.hv.2
  have u4:=h.q.hX
  have u5:=h.q.ha
  have u6:=h.q.he.1
  have u7:=h.q.hp
  have v0:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,ubq,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact XF (q8 AfK 2 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact XF (q8 AfK 3 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact LB fun J=>q12 Ap7 5 J n u4 d h.b0 h.so un av hg ie m wax0
   ·obtain o|o:=ubS u7 (by decide) 6;exact XF (q9 AfO 4 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=step53 k 8;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;exact LB fun J=>q11 Ap5 9 J n u4 x h.b0 h.so ie g0x0 wax0 o l s;exact XF (q8 ApZ 4 x u3 h.b0 h.so hg m wax0 l s0);obtain s|s:=step53 r 14;exact XF (q5 ApT 1 u5 hg m wax0 l s);rcases h.uCases with f0|⟨f0,n0,t0,x0,u1⟩;obtain t|t:=ubS u7 (by decide) 7;exact LB fun J=>q11 Ap5 10 J n u4 u2 g0x0 wax0 j l s f0 t;exact LB fun J=>q11 Ap5 11 J n u4 u6 h.b0 h.so g0x0 wax0 j f0 t;exact LB fun J=>q12 Ap7 6 J n u4 h.b0 h.so um hg ie m wax0 j l t0;obtain l|l:=ubS u7 (by decide) 7;exact XF (q6 ApV 3 d hg m wax0 p0 c1 l);exact XF (q7 ApX 6 u2 ie hw m g0x0 j p0 l)
   ·obtain o|o:=ubS u7 (by decide) 5;exact XF (q9 Ap1 2 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=step53 r 12;exact XF (q9 Ap1 3 x u5 h.b0 h.so hg ie m wax0 o l);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=ubS u7 (by decide) 6;obtain t|t:=step53 w 19;exact LB fun J=>q11 Ap5 12 J n u2 g0x0 wax0 wax2 j l s f0 t;obtain e0|e0:=step53 i 0;exact XF (q7 ApX 7 d x h.b0 h.so wax0 f0 t e0);rcases h.ueM high with ⟨j0,o1⟩|j0|⟨j0,o1,l1,s1⟩|⟨j0,o1,l1,s1⟩;obtain o0|o0:=h.byT74 0;exact XF (q2 Afy 0 s j0 o0);obtain m0|m0:=ubS (ubj a) (by decide) 0;exact LB fun J=>q13 Ap9 18 J n ay m g0x0 wax0 wax2 j l s f0 e0 m0;exact XF (q10 Ap3 13 d x u3 h.b0 h.so ya hg m wax0 f0 m0);exact LB fun J=>q12 Ap7 7 J n m g0x0 wax0 wax2 j l s f0 e0 j0;exact XF (q9 Ap1 4 d x u3 h.b0 h.so hg m wax0 f0 o1);exact XF (q9 Ap1 5 d x h.b0 h.so hg m wax0 f0 l1);exact LB fun J=>q11 Ap5 13 J n u6 h.b0 h.so g0x0 wax0 wax2 j s f0;exact LB fun J=>q12 Ap7 8 J n u3 h.b0 h.so um hg ie m wax0 wax2 j s0;obtain l|l:=ubS u7 (by decide) 6;exact XF (q6 ApV 4 d hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 9 J n u2 ie m g0x0 wax0 wax2 p0 a1 l
   ·obtain o|o:=step53 r 10;exact XF (q8 AfK 24 x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=ubS u7 (by decide) 5;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=step53 w 21;obtain t|t:=step53 i 0;exact XF (q9 Ap1 1 d x u5 h.b0 hg la m wax0 l t);exact LB fun J=>q11 Ap5 14 J n g0x0 wax0 wax1 o j l s f0 t;exact XF (q7 ApX 8 d x u3 h.b0 h.so wax0 l f0);exact XF (q9 Ap1 6 d x u3 h.b0 h.so hg m wax0 l s0);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain t|t:=h.byT74 0;exact XF (q2 Afy 0 s f0 t);obtain e0|e0:=step53 k 10;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q11 Ap5 15 J n u6 u2 g0x0 wax0 wax1 j l s e0;exact LB fun J=>q12 Ap7 10 J n u6 u2 m g0x0 wax0 wax1 j l s f0;obtain t|t:=ubS (ubj a) (by decide) 0;exact XF (q2 Afy 3 ay n0 t);obtain e0|e0:=step53 k 10;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q12 Ap7 11 J n u6 u2 m g0x0 wax0 wax1 j s n0 e0;exact LB fun J=>q12 Ap7 12 J n h.b0 h.so hg m wax0 wax1 j l s t0;obtain f0|f0:=step53 r 12;exact XF (q9 Ap1 7 x h.b0 h.so hg ie m wax0 l s0 f0);exact LB fun J=>q11 Ap5 16 J n u6 h.b0 h.so um g0x0 wax0 wax1 j f0;obtain l|l:=step53 r 12;exact XF (q5 ApT 2 hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 13 J n u2 ie m g0x0 wax0 wax1 j p0 a1 l
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with o|⟨o,h0,c0,w0,j1,n1⟩;exact LB fun J=>q12 Ap7 14 J n u4 u6 av ie lm m v0 g0x0 wax0 o;exact LB fun J=>q12 Ap7 15 J n u4 u2 ie m v0 g0x0 wax0 o h0 n1
    ·exact LB fun J=>q11 Ap5 17 J n u4 d u2 uv ie v0 high.w5 g0x0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact LB fun J=>q12 Ap7 16 J u4 u6 u2 u5 h.b0 h.so av ie m v0 g0x0 g0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with o|⟨o,h0,c0⟩|o;exact LB fun J=>q12 Ap7 17 J u4 u3 h.b0 h.so un av ie m g0x0 g0x1 o;exact LB fun J=>q12 Ap7 18 J u6 h.b0 h.so av ie m v0 g0x0 g0x1 o c0;exact LB fun J=>q11 Ap5 18 J u4 d u2 uv ie v0 high.w5 g0x0 g0x1 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact LB fun J=>q12 Ap7 19 J u4 u6 u2 u5 h.b0 h.so av cm ie m v0 g0x1

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7u:MixRules62 .psi 16 ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ 157589:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hi
  have y:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,m,u0,e1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=uAHp (by decide) l mix (by decide)
   obtain ⟨o,n,x,w0⟩:=mixZ
   linarith only[J,s,t,d,un,ut,ezr,erz,l,m,e1,w0]
  ·have mixZ:=uuq (by decide) l mix (by decide)
   try simp only[ubq,psiSpec] at mixZ
   obtain ⟨o,n⟩:=mixZ
   linarith only[J,s,y,t,d,un,ut,ue,erz,l,m,n]
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·linarith only[J,s,y,t,d,un,ut,ue,erz,l,m,n]
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·linarith only[J,s,y,t,d,un,ut,ue,erz,l,m,n]
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n,x⟩|⟨o,n,x⟩|⟨o,n⟩;obtain j|j:=h.byR74 1;exact q6 AfG 4 d ez kwz l j;linarith only[J,s,y,h.q.he.2,t,h.b0,h.so,ut,uk,ez,m,o,x,j];linarith only[J,s,y,h.q.he.2,t,h.b0,h.so,ut,uk,ez,kwz,l,m,x];linarith only[J,s,y,h.q.he.2,t,h.b0,h.so,ut,uk,ez,kwz,m,o,n]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hi
  have d:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=ust mix m
   rcases hf with j|j;linarith only[J,d,x,y,h.q.hv.2,h.q.hK,h.b0,h.so,ut,uk,cm,hg,n,t,j];linarith only[J,d,x,y,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,cm,hg,m,n,t,j]
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=uip mix m (by decide)
    rcases hf with l|l;linarith only[J,d,x,y,h.b0,h.so,ut,uv,cm,hg,ie,m,n,y0,l];linarith only[J,d,x,y,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,cm,hg,m,n,y0,l]
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     linarith only[J,d,x,y,h.q.hv.2,h.b0,h.so,ut,uv,gr,m,n,o,p0,k0]
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     linarith only[J,d,x,y,h.q.hv.2,h.b0,h.so,ut,uv,gr,m,n,j,p0,k0]
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      linarith only[J,d,x,y,h.b0,h.so,ut,uv,ie,m,n,j,p0,l,s0]
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      linarith only[J,d,x,y,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,m,n,j,p0,l,s0]
  ·rcases usu mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;linarith only[J,x,y,h.b0,h.so,ut,uv,cm,ie,gr,her,m,u0,t,c0];linarith only[J,d,x,y,ut,uv,cm,ie,gr,her,hw,u0,o,t]
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,d,x,y,ut,uv,cm,ie,gr,her,hw,m,u0,t]
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,d,x,y,ut,uv,cm,ie,gr,her,hw,m,n,t]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hi
  have d:=h.q.hc
  have u1:=h.q.ha
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     linarith only[J,d,m,n,u3,u1,h.b0,h.so,ut,av,hg,hs,hL,wax1,o,l,x]
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     linarith only[J,d,m,n,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,hL,wax1,o,l,x]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     linarith only[J,d,m,n,u3,u1,h.b0,h.so,ut,av,hg,hs,wax1,wax3,o,l,l0]
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     linarith only[J,d,m,n,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,wax1,wax3,o,l,l0]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     linarith only[J,d,m,n,u3,u1,h.b0,h.so,ut,av,hg,hs,wax1,wax3,o,l,l0]
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     linarith only[J,d,m,n,h.q.hv.2,h.b0,h.so,ut,uv,hg,hs,wax1,wax3,o,l,l0]
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     linarith only[J,d,m,n,u1,h.b0,h.so,un,ut,av,ue,hg,hs,lmu,wax2,o,k0]
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
     ·obtain f0|f0:=step53 w 0;linarith only[J,d,n,un,ut,ue,hk,g0x0,wax0,wax2,k0,s,f0];rcases h.uCases with d0|⟨d0,i1,x1,y1,z1⟩;obtain e0|e0:=step53 i 0;rcases uca nuq with j0|⟨j0,o1⟩;linarith only[J,d,m,n,h.b0,h.so,u2,hs,g0x0,wax0,wax2,o,k0,s,d0,j0];obtain o0|o0:=step53 k 0;exact q5 AfE 2 u3 h.b0 h.so f0 e0 o0;linarith only[J,d,m,n,u2,hk,g0x0,wax0,wax2,k0,s,f0,d0,o0];linarith only[J,d,m,h.b0,h.so,u2,re,hs,g0x0,wax0,wax2,k0,s,d0,e0];linarith only[J,d,m,n,uk,ur,hk,g0x0,wax0,wax2,k0,s,d0,i1]
     ·have vr:=hv s
      rcases uca nuq with f0|⟨f0,n0⟩;linarith only[J,d,m,n,h.b0,h.so,u2,hk,g0x0,wax0,wax2,o,k0,s,m1,f0];obtain d0|d0:=h.byR74 0;exact q2 Afy 1 m vr d0;linarith only[J,d,m,n,h.b0,h.so,u2,hk,g0x0,wax0,wax2,k0,s,m1,d0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain o|o:=nu2
   ·rcases nu with j|j;linarith only[J,m,n,u3,u1,h.b0,h.so,ut,av,cm,hs,hL,lmu2,g0x0,y2,y,o,j];linarith only[J,m,n,u1,h.b0,h.so,un,ut,av,ue,cm,hs,lmu2,g0x0,y2,y,o,j]
   ·rcases nu with j|j
    ·linarith only[J,m,n,u3,u1,h.b0,h.so,re,ut,av,cm,hs,lmu,g0x0,y2,y,o,j]
    ·rcases h.bucket hg with l|⟨l,x⟩|⟨l,x⟩|⟨l,x⟩
     ·exact q1 Afw 2 g0x0 l
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases uca nuq2 with f0|⟨f0,n0⟩;linarith only[J,m,n,h.b0,h.so,um,ut,hs,lmu2,g0x0,y2,y,o,j,x,s,f0];linarith only[J,m,n,h.b0,h.so,un,ut,ue,hs,g0x0,y2,y,j,x,s,f0,n0]
      ·have vr:=hv s
       rcases uca nuq2 with f0|⟨f0,n0⟩;linarith only[J,m,n,h.b0,h.so,u2,hs,lmu2,g0x0,y2,y,o,j,x,s,m1,f0];linarith only[J,m,n,h.b0,h.so,u2,hk,g0x0,y2,y,j,x,s,m1,vr,f0,n0]
     ·linarith only[J,m,n,h.b0,h.so,re,ut,ue,hs,rv,lmu2,y2,y,o,j,l,x]
     ·linarith only[J,m,n,h.b0,h.so,re,ut,ue,hs,rv,lmu2,y2,y,o,j,l,x]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have t:=h.q.hL
  have x:=h.q.hc
  have u0:=h.q.hi
  have u3:=h.q.hv.1
  have u4:=h.q.hv.2
  have u5:=h.q.ha
  have u6:=h.pay.pole.1
  have u8:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 2 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·exact q8 AfK 3 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·obtain ⟨o,d,c0⟩:=mixCell
    linarith only[J,x,m,u3,h.b0,h.so,ut,av,hg,ie,la,n,wax0,wax1,wax2,c0]
   ·obtain ⟨o,d⟩:=mixCell
    obtain j|j:=h.byR74 6;exact q9 AfO 4 m u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;linarith only[J,x,t,m,u3,h.b0,h.so,u6,hg,la,n,wax0,wax1,d,j,l];linarith only[J,x,t,m,u0,u3,h.b0,h.so,um,hg,n,wax0,wax1,d,g0,k0]
   ·obtain ⟨o,d,c0,w0⟩:=mixCell
    linarith only[J,x,m,u3,h.b0,h.so,ut,av,hg,ie,la,n,wax0,wax1,wax3,w0]
   ·obtain ⟨o,d,c0⟩:=mixCell
    obtain j|j:=step53 r 10;exact q8 AfK 24 u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;obtain s|s:=step53 w 21;obtain f0|f0:=step53 i 0;obtain d0|d0:=h.byR74 5;exact q9 AfO 14 m u3 u5 h.b0 hg la n wax0 f0 d0;rcases h.vCases with e0|⟨e0,h1,d1,p1,k1,v1⟩;linarith only[J,x,t,u0,u6,g0x0,wax0,wax2,c0,l,s,d0,e0];linarith only[J,x,t,u0,u6,ie,n,g0x0,wax0,wax2,c0,l,d0,e0,h1];linarith only[J,x,t,m,u4,u6,g0x0,wax0,wax2,c0,j,l,s,f0];rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;linarith only[J,x,t,m,u3,u4,h.b0,h.so,g0x0,wax0,wax2,c0,l,s,f0];exact q8 AfM 8 u3 u4 h.b0 h.so n g0x0 wax0 s f0;obtain d0|d0:=h.byR74 5;exact q7 AfI 12 m u3 u4 hg n n0 t0 d0;linarith only[J,x,t,m,u3,h.b0,h.so,u6,g0x0,wax0,wax2,c0,l,s,d0];linarith only[J,x,t,m,u3,h.b0,h.so,u6,hg,n,wax0,wax2,c0,l,s,t0];linarith only[J,x,t,m,u0,u3,h.b0,h.so,um,hg,n,wax0,wax2,c0,g0,k0]
   ·obtain ⟨o,d,c0,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;obtain s|s:=h.byT74 0;linarith only[J,x,m,u0,av,lm,high.w5,g0x0,wax0,wax1,wax2,c0,j,l,s];linarith only[J,x,m,u0,u5,av,lm,n,g0x0,wax0,wax1,wax2,c0,j,s];obtain s|s:=step53 k 13;linarith only[J,x,u5,ut,lm,n,g0x0,wax0,wax1,wax2,c0,j,l,k0,s];linarith only[J,x,m,u0,u5,ut,hg,n,wax0,wax1,wax2,c0,j,l,s];obtain s|s:=step53 k 13;exact q8 AfK 4 m lm n g0x0 wax0 j g0 s;linarith only[J,x,m,u0,u5,ut,hg,n,wax0,wax1,wax2,c0,j,l,s];linarith only[J,x,m,u4,ut,lm,n,g0x0,wax0,wax1,wax2,c0,j,l,g0];linarith only[J,x,m,u4,ut,lm,n,g0x0,wax0,wax1,wax2,c0,j,l,g0];linarith only[J,x,m,u0,u6,n,u8,g0x0,wax0,wax1,wax2,c0,j,p0,a1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d⟩:=mixCell
     rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;obtain s|s:=h.byT74 0;linarith only[J,x,t,m,u0,av,lm,high.w5,g0x0,wax0,y7,d,j,l,s];linarith only[J,x,t,m,u0,u5,av,lm,n,g0x0,wax0,y7,d,j,s];obtain s|s:=step53 k 17;linarith only[J,x,t,u5,ut,lm,n,g0x0,wax0,y7,d,j,l,k0,s];linarith only[J,x,t,m,u0,u5,ut,hg,n,eq7,y7,d,j,l,s];obtain s|s:=step53 k 17;exact q8 AfM 9 m lm n g0x0 wax0 j g0 s;linarith only[J,x,t,m,u0,u5,ut,hg,n,eq7,y7,d,j,l,s];linarith only[J,x,t,m,u4,ut,lm,n,g0x0,wax0,y7,d,j,l,g0];linarith only[J,x,t,m,u4,ut,lm,n,g0x0,wax0,y7,d,j,l,g0];linarith only[J,x,t,m,u0,u6,n,u8,g0x0,wax0,y7,d,j,p0,a1]
    ·obtain ⟨o,d⟩:=mixCell
     linarith only[J,x,t,m,u0,ut,uv,av,lm,n,u8,g0x0,wax1,ge8,d]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb2 g0x0 with j|⟨j,p0⟩|j;linarith only[J,t,m,u3,u4,h.b0,h.so,ut,av,la,n,g0x0,g0x1,y,y2,j];linarith only[J,m,u3,u4,h.b0,h.so,ut,av,la,n,g0x0,g0x1,y,y2,j,p0];obtain l|l:=step53 r 21;linarith only[J,t,m,u3,u5,ut,av,lm,u8,g0x0,g0x1,y,y2,j,l];rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=h.byR74 10;exact q2 Afy 19 m l f0;linarith only[J,t,m,u0,u6,high.w5,g0x0,g0x1,y,y2,o,j,s,f0];linarith only[J,t,m,u0,um,lm,high.w5,g0x0,g0x1,y,y2,o,j,r0,s0];rcases hb2 g0x0 with j|⟨j,p0⟩|j;linarith only[J,t,m,u0,h.b0,h.so,u6,n,g0x0,g0x1,y,y2,o,d,n1,j];linarith only[J,m,u0,h.b0,h.so,u6,n,g0x0,g0x1,y,y2,o,d,n1,j,p0];linarith only[J,t,m,u0,u6,n,u8,g0x0,g0x1,y,y2,o,d,n1,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;linarith only[J,t,m,u3,u4,h.b0,h.so,ut,av,la,n,g0x0,g0x1,y,y2,j];linarith only[J,m,h.b0,ut,av,lm,la,n,g0x0,g0x1,y,y2,o,j,p0];linarith only[J,t,m,u0,u5,ut,av,lm,n,g0x0,g0x1,y,y2,o,j];rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;linarith only[J,t,m,u0,h.b0,h.so,u6,n,g0x0,g0x1,y,y2,o,d,n1,j];linarith only[J,m,u0,u6,n,u8,g0x0,g0x1,y,y2,o,d,n1,j,p0];linarith only[J,t,m,u0,u6,n,u8,g0x0,g0x1,y,y2,o,d,n1,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[J,t,m,u0,h.b0,h.so,ut,av,lm,la,n,u8,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
