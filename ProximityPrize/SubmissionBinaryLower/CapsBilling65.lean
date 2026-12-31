import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower
section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
def uAF4(degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0<=600496274*(nLow-nOne)+300248277*nOne-281846351*nThree+100000200*(degK/2)+132931248*degU-232930848*degY-48721459*(524288+zDen-degR)+31234555*(zDen+degY/4)+160425736*degY-89588448*(524288+zDen)+16708008*zDen+9382748*(-16)+1735250*(6*(4*zDen+degY)+2*max 0 (8*zDen+2*degK-4*degU-4*degR))
def uA2y(degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (31000<=degY/\0<=264288188*(nLow-nOne)+233669929*nOne-220202540*nThree+100000200*(degK/2)+81986003*degU-181985603*degY-26772174*(524288+zDen-degR)+24906545*(zDen+degY/4)+50*degY-75309354*(524288+zDen)+13036010*zDen+7302174*(-16)+4503587*(2*zDen+degY/4)+2172663*(8*zDen+5*degY/2)) \/
 (degY<=11215/\0<=513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*degY-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2)) \/
 (11215<=degY/\degY<=31000/\0<=513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*((2097152+133*degY)/320)-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2))
def u7e(degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop:=
 0<=560588055*(nLow-nOne)+280249196*nOne-263977135*nThree+100000200*(degK/2)+118268338*degU-218267938*degY-71822490*(524288+zDen-degR)+5514864*a65+17966444*(zDen+degY/4)+160792812*degY-57733685*(524288+zDen)+15812170*zDen+5450237*(-16)+3166738*(2*zDen+degY/4)+4405429*(4*zDen+5*degY/2+max 0 (8*zDen+2*degK-4*degU-4*degR))
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32<=degY)(sign:0<=8*zDen+2*degK-4*degU-4*degR)
  (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne<=24118*degK+50696*degU+14928*degR+258984*nLow)
  (credit65:uAF4 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32<=degY)(sign:8*zDen+2*degK-4*degU-4*degR<=0)
  (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne<=21206*degK+56520*degU+20752*degR+258984*nLow)
  (credit65:uAF4 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32<=degY)
  (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow)
  (credit65:uA2y degR zDen degK degU degY nLow nOne nThree):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m1 (b0:4*zDen+32<=degY)(tall:31000<=degY)(sign:0<=8*zDen+2*degK-4*degU-4*degR)
  (row:46446755904+34714*zDen+147437*degY+190922*nThree<=44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m0 (b0:4*zDen+32<=degY)(tall:31000<=degY)(sign:8*zDen+2*degK-4*degU-4*degR<=0)
  (row:46446755904+68538*zDen+147437*degY+190922*nThree<=35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m1 (b0:4*zDen+32<=degY)(sign:0<=8*zDen+2*degK-4*degU-4*degR)
  (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree<=1826304*degK+2691072*degU+1353984*degR+7680000*nLow)
  (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m0 (b0:4*zDen+32<=degY)(sign:8*zDen+2*degK-4*degU-4*degR<=0)
  (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree<=1466112*degK+3411456*degU+2074368*degR+7680000*nLow)
  (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m1 (b0:4*zDen+32<=degY)(sign:0<=8*zDen+2*degK-4*degU-4*degR)
  (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne<=26358*degK+46216*degU+10784*degR+258984*nLow)
  (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m0 (b0:4*zDen+32<=degY)(sign:8*zDen+2*degK-4*degU-4*degR<=0)
  (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne<=21766*degK+55400*degU+19968*degR+258984*nLow)
  (credit65:u7e degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32<=degY)
  (row:171966464+244*zDen+134*degY+640*nThree<=118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
inductive DirectCaps67 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32<=degY)
  (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow)
  (credit65:uA2y degR zDen degK degU degY nLow nOne nThree):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32<=degY)
  (row:171966464+244*zDen+134*degY+640*nThree<=118*degK+304*degU+152*degR+640*nLow):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def uhg(x:ℕ->ℚ):Prop:=((x 4)>=(0:ℚ))
def uhV(x:ℕ->ℚ):Prop:=((x 5)>=(0:ℚ))
def uhZ(x:ℕ->ℚ):Prop:=((x 6)>=(0:ℚ))
def uBSP(x:ℕ->ℚ):Prop:=((x 7)>=(0:ℚ))
def uBSS(x:ℕ->ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))<=(75001:ℚ))
def uBST(x:ℕ->ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def uBSU(x:ℕ->ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def uBSV(x:ℕ->ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def uhN(x:ℕ->ℚ):Prop:=((x 12)>=(0:ℚ))
def uhl(x:ℕ->ℚ):Prop:=((x 8)<=(x 1))
def uhW(x:ℕ->ℚ):Prop:=(((x 9)+(2:ℚ))<=(x 1))
def uhP(x:ℕ->ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))<=((2:ℚ)*(x 1)))
def uhX(x:ℕ->ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))<=((2:ℚ)*(x 1)))
def uhh(x:ℕ->ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def uhY(x:ℕ->ℚ):Prop:=((x 19)<=(x 18))
def uhi(x:ℕ->ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))<=((x 8)+(x 9)))
def uhj(x:ℕ->ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def uhk(x:ℕ->ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))<=((9:ℚ)*(x 1)))
def uBSO(x:ℕ->ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))<=(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def uAoe(x:ℕ->ℚ):Prop:=(((x 17)+(x 14))<=((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def uAof(x:ℕ->ℚ):Prop:=(((x 17)+(x 14))<=((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def uBSQ(x:ℕ->ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))<=(0:ℚ))
def uBSR(x:ℕ->ℚ):Prop:=((x 16)>=(0:ℚ))
structure NativeRows (x:ℕ->ℚ):Prop where
 row0:uhg x
 row1:uhV x
 row2:uhZ x
 row3:uBSP x
 row4:uBSS x
 row5:uBST x
 row6:uBSU x
 row7:uBSV x
 row8:uhN x
 row9:uhl x
 row10:uhW x
 row11:uhP x
 row12:uhX x
 row13:uhh x
 row14:uhY x
 row15:uhi x
 row16:uhj x
 row17:uhk x
 row18:uBSO x
 row30:uBSQ x
 row31:uBSR x
def FirstPlaneUpper(x:ℕ->ℚ):Prop:=uAoe x\/uAof x
def ut8(x:ℕ→ℚ):=x 11<=x 13+x 1-4
def umR(x:ℕ→ℚ):=x 11<=2*x 13+2*x 12-2
def ShiftedUpper(x:ℕ→ℚ):=ut8 x\/umR x
def uAY9(x:ℕ→ℚ):Prop:=x 11<=x 10
def utU(x:ℕ→ℚ):Prop:=x 11<=2*x 8+4*x 14
def PolarUpper(x:ℕ→ℚ):Prop:=uAY9 x\/utU x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 1800000
def leadingObjective(x:ℕ->ℚ)(z:ℚ):ℚ :=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def directObjective(x:ℕ->ℚ)(z:ℚ):ℚ :=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def uhL(x:ℕ->ℚ)(z:ℚ):ℚ :=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def terminalPrices(x:ℕ->ℚ)(z:ℚ):Prop :=
 300249<=directObjective x z\/302880<=leadingObjective x z\/294516<=uhL x z
def qDegree(x:ℕ->ℚ):ℚ:=524288+(x 18-x 19)/2
def uDegree(x:ℕ->ℚ):ℚ:=x 17+x 15-x 19
def yDegree(x:ℕ->ℚ):ℚ:=x 15-2*x 19
def sRow(x:ℕ->ℚ):Prop :=
 4*x 6-2*x 5-3*x 4<=x 10+x 14-qDegree x
def ufj(x:ℕ->ℚ):Prop :=
 4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
  260*(x 4+x 5)+260*x 6)+127*yDegree x<=0
def url(x:ℕ->ℚ):Prop :=
 qDegree x+2*yDegree x<=x 10/2+uDegree x+x 14+2*x 6+2*(x 4+x 5)
def upy(x:ℕ->ℚ):Prop :=
 80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
  15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5<=0
def uo1(x:ℕ->ℚ):Prop :=
 40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
  15*yDegree x-72*(x 4+x 5)+120*x 6<=0
def lossE(x:ℕ->ℚ):Prop :=
 44*(524288-x 14)+16*x 18-22*x 19 <=
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DegreeRows (x:ℕ->ℚ):Prop where
 n0:terminalSmall.uhg x
 n1:terminalSmall.uhV x
 n3:terminalSmall.uhZ x
 p8:terminalSmall.uhN x
 p9:terminalSmall.uhl x
 p10:terminalSmall.uhW x
 p11:terminalSmall.uhP x
 p12:terminalSmall.uhX x
 p13:terminalSmall.uhh x
 p14:terminalSmall.uhY x
 p15:terminalSmall.uhi x
 p16:terminalSmall.uhj x
 p17:terminalSmall.uhk x
 odd:2*x 18+1<=x 15
 first:terminalSmall.FirstPlaneUpper x
 shifted:terminalSmall.ShiftedUpper x
 polar:terminalSmall.PolarUpper x
 s:sRow x
theorem uAAX{x:ℕ->ℚ}(row:DegreeRows x) :
  x 11-x 13-x 1+7/2-x 12/2<=0 \/
   (terminalSmall.umR x/\terminalSmall.utU x /\
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0):=by
 have p8:=row.p8
 have p11:=row.p11
 have p12:=row.p12
 have p10:=row.p10
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 rcases row.shifted with c | c
 ·unfold terminalSmall.ut8 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.uAY9 at p
   exact Or.inl (by linarith only[c,p,p11])
  ·refine Or.inr ⟨c,p, ?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.uAoe at f
    linarith only[p12,f]
   ·unfold terminalSmall.uAof at f
    linarith only[p10,f]
end ProximityPrize.SubmissionBinaryLower.ucl
section
namespace ugh
open ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Site (i b v K r e w:ℤ):Prop where
 ii:0<=i
 bi:b<=i
 bn:0<=b
 vn:0<=v
 iv:i+v<=1
 en:0<=e
 eu:e<=1
 er:(r-e)%2=0
 rn:0<=r
 k:-i<=K
 so:4*v-3*i+b<=2*K-w
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0<=a
 av:v=1->a=1
 cn:0<=c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w<=r+i\/(w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2 /\
  (G=P\/(2*P<=G/\2*G<=3*c)))
def gain(side:Bool)(j l:ℕ)(i b v K r e w G L a:ℤ):ℤ :=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ}{j l:ℕ}{side:Bool}
def Depth(l:ℕ)(G L t:ℤ):Prop :=
 (l=1 -> -2<=L/\(L<0->t%4=2)) /\
 (2<=l->32∣G/\t%4=0/\(0< G -> -G<=8*L))
theorem uBB6(j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero=>decide
 | succ j ih =>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1\/(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem upK(j l:ℕ)(G h u d:ℤ)
  (j3:3<=j)(hl:l+3<=j\/(j=3/\l=1))
  (he:h=(2:ℤ)^l)(hg:(2:ℤ)^j∣G)(g8:8<=G)
  (dl:-(u % 2)<=d)(bad:24*(h*d) < -G) :
  (8*(h*d)=-G/\G%3≠0/\(8*(h*u)<=9*G\/11*G<=8*(h*u))) \/
   (16*(h*d)=-G/\G%3≠0/\(16*(h*u)<=21*G\/23*G<=16*(h*u))) \/
   (h*d=-2/\(G=8\/G=16\/G=24\/G=32\/G=40)/\(h*u)%4=2):=by
 have hp:0<h:=by rw[he];positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d=-1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at bad ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain⟨q,hq⟩:=hg
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
<;>ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1\/(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq];ring
   have lo:1<=(2:ℤ)^k*q:=by
    by_contra! hn
    rw[eq] at g8
    have hh:=mul_nonpos_of_nonneg_of_nonpos (show 0<=8*h by positivity) (show (2:ℤ)^k*q<=0 by omega)
    omega
   have hi:(2:ℤ)^k*q<3:=by
    by_contra! hn
    have hh:=mul_le_mul_of_nonneg_left hn (show 0<=8*h by positivity)
    omega
   omega
  have branches:G=8*h\/G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq];ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases branches with gEq|gEq
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,<- pow_add]
    exact uBB6 _
   refine Or.inl ⟨by omega,gmod, ?_⟩
   rw[gEq]
   have hu:u<=9\/11<=u:=by omega
   rcases hu with hu | hu
   ·left;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,<- pow_add]
    exact uBB6 _
   refine Or.inr (Or.inl ⟨by omega,gmod, ?_⟩)
   rw[gEq]
   have hu:u<=21\/23<=u:=by omega
   rcases hu with hu | hu
   ·left;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem uAVj{h t C G a w r i d1 L:ℤ}
  (hp:0<h)(gdiv:2*h∣G)(hc:2*C<=r+i)
  (cn:0<=C)(d1n:0<=d1)(an:0<=a)(hw:w-G+h<=i)
  (log:h*(t-t%2)<=L)
  (order:min (a+2*G-w-r) (G+d1-C)<=h*t) :
  G-L<=r+i:=by
 have loss:=mul_le_mul_of_nonneg_left (show t%2<=1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at loss
 have ht:h*t-h<=L:=by linarith only[log,loss]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin,_⟩ | ⟨hmin,_⟩
 ·rw[hmin] at order
  linarith only[order,ht,hw,an]
 ·rw[hmin] at order
  by_cases ch:h<=C
  ·linarith only[order,ht,hc,d1n,ch]
  ·obtain⟨k,ke⟩:=gdiv
   have te:2*k<=t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t<=2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke];ring
    omega
   have te':2*k<=t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left te' hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke];ring
   linarith only[hh,log,ee,hc,cn]
theorem upM(j l:ℕ)(G h u d z t:ℤ)
  (hl:l+3<=j\/(j=3/\l=1))(he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G)(zd:(2:ℤ)^j∣z)(ord:h*u=z+t)
  (lo:-(u%2)<=d):Depth l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3<=j:=by omega
  have d32:(32:ℤ)∣G :=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he];exact pow_dvd_pow 2 l2) _
  refine⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,<-pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have large:=Int.le_of_dvd gp div
  have dp:-1<=d:=by omega
  have hp:0<h:=by rw[he];positivity
  linarith only[large,mul_le_mul_of_nonneg_left dp hp.le]
theorem uAR7{h z u y d:ℤ}(hp:0<h)(zd:2*h∣z)
  (ordEq:h*u=z+y)(log:-(u%2)<=d) :
  -y<=h*d\/y<=h*d:=by
 obtain⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,<- mul_assoc,show h*2=2*h by ring,<- ke];omega
 have hn:-h<=h*d:=by
  have d1:-1<=d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0<=d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k <=-1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,<- dy] at hh
   omega
  ·left
   have high:1<=u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,<- dy] at hh
   omega
end ugh
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
def uqt(x:ℕ→ℚ)(z:ℚ):Prop:=
 ((19493348-x 1-944*x 4-944*x 5+5746*x 6<0\/10000000*x 1+25359682*x 4+12679033*x 5-12110500*x 6<3188667082041) /\
  (19730447-x 1-1232*x 4-1232*x 5+6968*x 6<0\/10000000*x 1+24880840*x 4+12439614*x 5-11617203*x 6<3204031884844) /\
  (9179738-x 1-266*x 4-266*x 5+1552*x 6+652*x 25<0\/10000000*x 1+25160181*x 4+12576842*x 5-11896505*x 6+3261143*x 25<3195856837851\/3375023-x 1-172*x 4-172*x 5+1070*x 6+384*10000<0\/10000000*x 1+25276482*x 4+12633427*x 5-11886707*x 6+3123203*10000<3198728382941) /\
  (27161576-x 1-244*x 4-244*x 5+1414*x 6+824*x 25<0\/10000000*x 1+25197843*x 4+12595210*x 5-11836191*x 6+3998529*x 25<3198895522313\/3375023-x 1-172*x 4-172*x 5+1070*x 6+384*10000<0\/10000000*x 1+25276482*x 4+12633427*x 5-11886707*x 6+3123203*10000<3198728382941) /\
   (3375023-x 1-172*x 4-172*x 5+1070*x 6+384*x 25<0\/10000000*x 1+25276482*x 4+12633427*x 5-11886707*x 6+3123203*x 25<3198728382941)) /\
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<293504000000
 /\ 1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<298516000000
 /\ ((x 20+x 5<=60000->3648*(x 20+x 22)+160*x 1<=290000000->0<=(-1274248)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6->1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319407003010) /\
   (x 20+x 5<=60000->3648*(x 20+x 22)+476*x 1<=290000000->0<=(-1274248)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6->(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<319736502724/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320272325760\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<409735653677400)))) /\
    (x 20+x 5<=80000->0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6->1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292027152550) /\
    (x 20+x 5<=80000->2702*x 20+600*x 1<=270000000->0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6->1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<292824179590)
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ)(z:ℚ):Prop where
 row:DegreeRows x
 hz:z<=x 8
 short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6
 cor:url x
 op1:uhL x z<294516
 op2:leadingObjective x z<302880
 op3:directObjective x z<300249
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Plain53 (x:ℕ→ℚ)(z:ℚ):Prop where
 hz:z<=x 8
 n0:0<=x 4
 n1:0<=x 5
 n3:0<=x 6
 p8:0<=x 12
 p9:x 8<=x 1
 p10:x 9+2<=x 1
 p11:x 10+x 12+5<=2*x 1
 p12:2*x 13+x 12+3<=2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19<=x 18
 p15:2*x 17+x 15+1<=x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1
 odd:2*x 18+1<=x 15
 s:4*x 6-2*x 5-3*x 4<=x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)<=x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<300249
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<302880
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<294516
 r0:52+8*x 11+16*x 17<=17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18<=22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18<=3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18<=39*x 1+14*x 13
theorem Core48.uii{x:ℕ→ℚ}{z:ℚ}(base:Core48 x z):Plain53 x z:=by
 obtain⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base;unfold uhL at op1;unfold leadingObjective at op2;unfold directObjective at op3
 have disj:=uAAX row
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10;unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13;unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16;unfold terminalSmall.uhk at p17;unfold sRow qDegree at s;unfold url qDegree uDegree yDegree at cor;refine⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩;rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p9,p10,p13,p15,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p9,c1,c2,c3];rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p8,p9,p10,p13,p15,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,c1,c2,c3];rcases disj with cc|⟨c1,c2,c3⟩;linarith only[p9,p10,p15,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,c1,c3,c2];rcases disj with cc|⟨c1,c2,c3⟩
 linarith only[p9,p10,p11,p13,p15,p16,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p12,p13,p16,p17,c1,c3,c2]
structure Density53 (x:ℕ→ℚ)(z:ℚ):Prop where
 q0:11*x 10<=5533079+29*x 5+100*x 6
 more:(20320<=x 4+x 5)\/(15911<=x 6)\/(22832<=x 4+x 5+x 6)
structure Residual53 (x:ℕ→ℚ)(z:ℚ):Prop where
 q0:20*z<=4736092+21*x 5+100*x 6
 more:(z<=236330)\/(244140000+250*z<=1000*x 1+1538*(x 4+x 5))
structure Geometric53 (x:ℕ→ℚ)(z:ℚ):Prop where
 q0:9697*z+28232*x 17+100000*x 19<=2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
 more:(4194303+8*x 6<=3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))\/(80231<=2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)\/(-1<=2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure Weighted53 (x:ℕ→ℚ)(z:ℚ):Prop where
 q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12<=196896974148+1000000*x 6
 q1:1191*z+24*x 8+852*x 10+568*x 11<=968312522+10000*x 6+568*x 13
 more:Density53 x z\/Residual53 x z
structure Exposure53 (x:ℕ→ℚ)(z:ℚ):Prop where
 q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19<=11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
 q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19<=17513145128+88945*x 6+8995*x 13+3745*x 18
 q2:119128*z+48927*x 10+214656*x 17+693400*x 19<=96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
 more:Weighted53 x z\/Geometric53 x z
end
end
section
structure Tight71 (x:ℕ→ℚ)(z:ℚ):Prop where
 low:x 4+x 5<=19000
 high:x 6<=19000
 den:205200<=z
 area:x 4+x 5+x 6<=22832
 size:4*x 1+5*(x 4+x 5)<=1048577+z
 gap:x 1+(x 4+x 5)<=96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)<=342400
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5<=134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4194303+8*x 6 \/
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)<=3145727+6*x 6
structure Fits60 (x:ℕ→ℚ)(z:ℚ):Prop where
 low:x 4+x 5<=20272
 high:x 6<=23813
 den:193329<=z
 area:x 4+x 5+x 6<=24100
 size:4*x 1+5*(x 4+x 5)<=1048577+z
 gap:x 1+(x 4+x 5)<=108829+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)<=348200
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5<=150000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)<=4194303+8*x 6 \/
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)<=3145727+6*x 6
theorem Tight71.relax{x:ℕ→ℚ}{z:ℚ}(p:Tight71 x z)(h:0<=x 6):Fits60 x z :=
 ⟨p.low.trans (by norm_num),p.high.trans (by norm_num),le_trans (by norm_num) p.den,p.area.trans (by norm_num),p.size,p.gap.trans (by linarith only),p.width.trans_le (by linarith only),p.range.trans (by norm_num),p.spread.trans (by linarith only),
  p.volume.trans (by norm_num),p.variation.trans_le (by have hm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _);linarith only[h,hm]),p.close67⟩
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitFits60
section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.ucl
structure StableGuard63 (x:ℕ→ℚ)(z:ℚ):Prop where
 short41b:1000*x 1+1278*(2*x 4+x 5)<=318991000+1210*x 6
 wr72:1000*x 1+1275*(2*x 4+x 5)<=319110000+1200*x 6
 highPeak72:1000*x 1+1240*(2*x 4+x 5)<=320048000+1170*x 6
 short63:1000*x 1+1266*(2*x 4+x 5)<=319387000+1186*x 6
 cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<284690000000
 cross13:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<294897000000
 cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<291981000000
 cross18:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<294721000000
 crossCubic:620832000<2388*(x 4+x 5)+2796*z \/
  1000000*x 1+2221727*x 4+1110712*x 5-1106960*x 6-110208*z<284405000000
 crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<288156000000
 nqFour76:1000000*x 1+2282276*x 4+1140995*x 5-1098913*x 6-99221*z<287380571170
 cross22:1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z<293504000000
 crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<287426256306
 crossEven73:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<281180678456
 crossEven73x77:1000000*x 1+2149203*x 4+1074423*x 5-1080019*x 6-124132*z<281081194092
 crossRear9:1000000*x 1+2170494*x 4+1085083*x 5-1059403*x 6-116374*z<282830299282
 cross145002:623725748+(-2366)*x 4+(-2366)*x 5+5992*x 6+(-2694)*z<0\/(-2830590938174)+10000000*x 1+21859579*x 4+10928086*x 5+(-10671644)*x 6+(-1152919)*z<0
 cross145024:649655798+(-2346)*x 4+(-2346)*x 5+4704*x 6+(-2650)*z<0\/(-2838359752702)+10000000*x 1+22044928*x 4+11020779*x 5+(-11012278)*x 6+(-1121234)*z<0
 cross145000:642406232+(-2554)*x 4+(-2554)*x 5+5120*x 6+(-2938)*z<0\/(-2815682980354)+10000000*x 1+21515429*x 4+10756066*x 5+(-10748764)*x 6+(-1217330)*z<0
 cross145030:669037496+(-2342)*x 4+(-2342)*x 5+4696*x 6+(-2646)*z<0\/(-2855114852050)+10000000*x 1+22452546*x 4+11224681*x 5+(-11215955)*x 6+(-1057454)*z<0
 cross145014:658482590+(-2620)*x 4+(-2620)*x 5+6508*x 6+(-2992)*z<0\/(-2819850916113)+10000000*x 1+21552439*x 4+10774626*x 5+(-10555341)*x 6+(-1199167)*z<0
 crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<290562452590
 crossEven75:567090294<2372*(x 4+x 5)+2770*z \/
  1000000*x 1+2110680*x 4+1055170*x 5-1040835*x 6-129311*z<280083222905
 crossEven75x77:567090294<2372*(x 4+x 5)+2770*z \/
  1000000*x 1+2112604*x 4+1056116*x 5-1042144*x 6-129445*z<279928655927
 new6800000:10000000000*x 1+22495389151*x 4+11246434167*x 5-10897119515*x 6-1038770340*z<2860071675947239
 new6800001:10000000000*x 1+21717438114*x 4+10857219896*x 5-10632218325*x 6-1183803623*z<2823319395623960
 new6800003:10000000000*x 1+21599000954*x 4+10797971822*x 5-10706072649*x 6-1208963402*z<2817624699193052
 new6800004:10000000000*x 1+22717846530*x 4+11357723139*x 5-10918747538*x 6-997281687*z<2872016563688897
 new6800005:10000000000*x 1+23306997069*x 4+11652427132*x 5-11164245188*x 6-910702535*z<2900128035088287
 new6800006:10000000000*x 1+22944587252*x 4+11471152239*x 5-11814834638*x 6-955120296*z<2884961725757882
 new6800008:10000000000*x 1+22875290228*x 4+11436508793*x 5-10887592326*x 6-948449367*z<2887473346352449
 new6800010:10000000000*x 1+22942470997*x 4+11470099399*x 5-10952439546*x 6-955141136*z<2884954171604474
 new6800011:10000000000*x 1+22930607267*x 4+11464163865*x 5-10950274254*x 6-957321446*z<2884263104910374
 new6800012:10000000000*x 1+22924173411*x 4+11460943321*x 5-11639164033*x 6-958561619*z<2883871317867769
 new6800014:10000000000*x 1+23380852263*x 4+11689368399*x 5-11610818743*x 6-900927837*z<2903704166385237
 new6800015:10000000000*x 1+22953260936*x 4+11475496631*x 5-11045649783*x 6-953248277*z<2885556237515128
 new6800016:10000000000*x 1+22956995178*x 4+11477362217*x 5-11101025204*x 6-952761753*z<2885711717201367
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStableGuard63
section UnitEvenSmall1663
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace ugh
open ProximityPrize.SubmissionBinaryLower
variable {P i b v kd r e w a G c:ℤ}
end ugh
end UnitEvenSmall1663
