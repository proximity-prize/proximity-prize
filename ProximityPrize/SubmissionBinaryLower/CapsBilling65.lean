import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower


section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
/-At level sixteen keep a second valuation inequality before discarding the DP2. -/
def G2W (AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop:=
 0≤600496274*(AHD-AJi)+300248277*AJi-281846351*ADw+100000200*(AE7/2)+132931248*AEq-232930848*mY-48721459*(524288+lU-AEy)+31234555*(lU+mY/4)+160425736*mY-89588448*(524288+lU)+16708008*lU+9382748*(-16)+1735250*(6*(4*lU+mY)+2*max 0 (8*lU+2*AE7-4*AEq-4*AEy))
def Mpw (AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop:=
 (31000≤mY∧0≤264288188*(AHD-AJi)+233669929*AJi-220202540*ADw+100000200*(AE7/2)+81986003*AEq-181985603*mY-26772174*(524288+lU-AEy)+24906545*(lU+mY/4)+50*mY-75309354*(524288+lU)+13036010*lU+7302174*(-16)+4503587*(2*lU+mY/4)+2172663*(8*lU+5*mY/2))∨
 (mY≤11215∧0≤513600360*(AHD-AJi)+256800350*AJi-241999900*ADw+100000200*(AE7/2)+100000350*AEq-199999950*mY-23985714*(524288+lU-AEy)+53046925*(lU+mY/4)+143200050*mY-95756200*(524288+lU)+25462532*lU+8025000*(-16)+4243750*(8*lU+5*mY/2))∨
 (11215≤mY∧mY≤31000∧0≤513600360*(AHD-AJi)+256800350*AJi-241999900*ADw+100000200*(AE7/2)+100000350*AEq-199999950*mY-23985714*(524288+lU-AEy)+53046925*(lU+mY/4)+143200050*((2097152+133*mY)/320)-95756200*(524288+lU)+25462532*lU+8025000*(-16)+4243750*(8*lU+5*mY/2))
def u7e (AEy lU AE7 AEq mY AHD AJi ADw a65:ℚ):Prop:=
 0≤560588055*(AHD-AJi)+280249196*AJi-263977135*ADw+100000200*(AE7/2)+118268338*AEq-218267938*mY-71822490*(524288+lU-AEy)+5514864*a65+17966444*(lU+mY/4)+160792812*mY-57733685*(524288+lU)+15812170*lU+5450237*(-16)+3166738*(2*lU+mY/4)+4405429*(4*lU+5*mY/2+max 0 (8*lU+2*AE7-4*AEq-4*AEy))
inductive LNo (AEy lU AE7 AEq mY AHD AJi ADw:ℚ):Prop where
 | p16m1 (b0:4*lU+32≤mY) (sign:0≤8*lU+2*AE7-4*AEq-4*AEy)
   (row:30761090304+16464*lU+23028*mY+118064*ADw+129428*AJi≤24118*AE7+50696*AEq+14928*AEy+258984*AHD)
   (EWc:G2W AEy lU AE7 AEq mY AHD AJi ADw):LNo AEy lU AE7 AEq mY AHD AJi ADw
 | p16m0 (b0:4*lU+32≤mY) (sign:8*lU+2*AE7-4*AEq-4*AEy≤0)
   (row:30761090304+28112*lU+23028*mY+118064*ADw+129428*AJi≤21206*AE7+56520*AEq+20752*AEy+258984*AHD)
   (EWc:G2W AEy lU AE7 AEq mY AHD AJi ADw):LNo AEy lU AE7 AEq mY AHD AJi ADw
end
section
inductive Eqe (AEy lU AE7 AEq mY AHD AJi ADw a65:ℚ):Prop where
 | aux16m0 (b0:4*lU+32≤mY)
   (row:30813519104+3696*lU+23719*mY+118064*ADw+129428*AJi≤24760*AE7+49520*AEq+11572*AEy+259096*AHD)
   (EWc:Mpw AEy lU AE7 AEq mY AHD AJi ADw):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | upper16m1 (b0:4*lU+32≤mY) (Avx:31000≤mY) (sign:0≤8*lU+2*AE7-4*AEq-4*AEy)
   (row:46446755904+34714*lU+147437*mY+190922*ADw≤44073*AE7+70646*AEq+29438*AEy+200000*AHD):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | upper16m0 (b0:4*lU+32≤mY) (Avx:31000≤mY) (sign:8*lU+2*AE7-4*AEq-4*AEy≤0)
   (row:46446755904+68538*lU+147437*mY+190922*ADw≤35617*AE7+87558*AEq+46350*AEy+200000*AHD):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | lower16m1 (b0:4*lU+32≤mY) (sign:0≤8*lU+2*AE7-4*AEq-4*AEy)
   (row:1970069770240+1078848*lU+1186859*mY+7626240*ADw≤1826304*AE7+2691072*AEq+1353984*AEy+7680000*AHD)
   (EWc:u7e AEy lU AE7 AEq mY AHD AJi ADw a65):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | lower16m0 (b0:4*lU+32≤mY) (sign:8*lU+2*AE7-4*AEq-4*AEy≤0)
   (row:1970069770240+2519616*lU+1186859*mY+7626240*ADw≤1466112*AE7+3411456*AEq+2074368*AEy+7680000*AHD)
   (EWc:u7e AEy lU AE7 AEq mY AHD AJi ADw a65):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | flat16m1 (b0:4*lU+32≤mY) (sign:0≤8*lU+2*AE7-4*AEq-4*AEy)
   (row:30821943552+28696*lU+22657*mY+118064*ADw+129428*AJi≤26358*AE7+46216*AEq+10784*AEy+258984*AHD)
   (EWc:u7e AEy lU AE7 AEq mY AHD AJi ADw a65):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | flat16m0 (b0:4*lU+32≤mY) (sign:8*lU+2*AE7-4*AEq-4*AEy≤0)
   (row:30821943552+47064*lU+22657*mY+118064*ADw+129428*AJi≤21766*AE7+55400*AEq+19968*AEy+258984*AHD)
   (EWc:u7e AEy lU AE7 AEq mY AHD AJi ADw a65):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
 | skip (b0:4*lU+32≤mY)
   (row:171966464+244*lU+134*mY+640*ADw≤118*AE7+304*AEq+152*AEy+640*AHD):Eqe AEy lU AE7 AEq mY AHD AJi ADw a65
inductive LFV (AEy lU AE7 AEq mY AHD AJi ADw a65:ℚ):Prop where
 | aux16m0 (b0:4*lU+32≤mY)
   (row:30813519104+3696*lU+23719*mY+118064*ADw+129428*AJi≤24760*AE7+49520*AEq+11572*AEy+259096*AHD)
   (EWc:Mpw AEy lU AE7 AEq mY AHD AJi ADw):LFV AEy lU AE7 AEq mY AHD AJi ADw a65
 | skip (b0:4*lU+32≤mY)
   (row:171966464+244*lU+134*mY+640*ADw≤118*AE7+304*AEq+152*AEy+640*AHD):LFV AEy lU AE7 AEq mY AHD AJi ADw a65
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def uhg (x:ℕ→ℚ):Prop:=((x 4)≥(0:ℚ))
def uhV (x:ℕ→ℚ):Prop:=((x 5)≥(0:ℚ))
def uhZ (x:ℕ→ℚ):Prop:=((x 6)≥(0:ℚ))
def RhH (x:ℕ→ℚ):Prop:=((x 7)≥(0:ℚ))
def RhK (x:ℕ→ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))≤(75001:ℚ))
def RhL (x:ℕ→ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def RhM (x:ℕ→ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def RhN (x:ℕ→ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def uhN (x:ℕ→ℚ):Prop:=((x 12)≥(0:ℚ))
def uhl (x:ℕ→ℚ):Prop:=((x 8)≤(x 1))
def uhW (x:ℕ→ℚ):Prop:=(((x 9)+(2:ℚ))≤(x 1))
def uhP (x:ℕ→ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))≤((2:ℚ)*(x 1)))
def uhX (x:ℕ→ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))≤((2:ℚ)*(x 1)))
def uhh (x:ℕ→ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def uhY (x:ℕ→ℚ):Prop:=((x 19)≤(x 18))
def uhi (x:ℕ→ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))≤((x 8)+(x 9)))
def uhj (x:ℕ→ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def uhk (x:ℕ→ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))≤((9:ℚ)*(x 1)))
def RhG (x:ℕ→ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))≤(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def CBI (x:ℕ→ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def CBJ (x:ℕ→ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def RhI (x:ℕ→ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))≤(0:ℚ))
def RhJ (x:ℕ→ℚ):Prop:=((x 16)≥(0:ℚ))
structure TFv (x:ℕ→ℚ):Prop where
 BFT:uhg x
 Azr:uhV x
 A6v:uhZ x
 Ayb:RhH x
 A3p:RhK x
 Awc:RhL x
 A0c:RhM x
 A4V:RhN x
 A5y:uhN x
 A7i:uhl x
 AvD:uhW x
 A4K:uhP x
 BHD:uhX x
 A6c:uhh x
 At5:uhY x
 BBw:uhi x
 A9I:uhj x
 BJ2:uhk x
 BEw:RhG x
 B1f:RhI x
 Br1:RhJ x
def IZk (x:ℕ→ℚ):Prop:=CBI x∨CBJ x
def ut8 (x:ℕ→ℚ):=x 11≤x 13+x 1-4
def umR (x:ℕ→ℚ):=x 11≤2*x 13+2*x 12-2
def LFZ (x:ℕ→ℚ):=ut8 x∨umR x
def JiD (x:ℕ→ℚ):Prop:=x 11≤x 10
def utU (x:ℕ→ℚ):Prop:=x 11≤2*x 8+4*x 14
def LG3 (x:ℕ→ℚ):Prop:=JiD x∨utU x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 1800000
def A0G (x:ℕ→ℚ) (z:ℚ):ℚ:=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def A0H (x:ℕ→ℚ) (z:ℚ):ℚ:=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def uhL (x:ℕ→ℚ) (z:ℚ):ℚ:=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def C5x (x:ℕ→ℚ) (z:ℚ):Prop:=
 299336≤A0H x z∨301874≤A0G x z∨293707≤uhL x z
def Nc (x:ℕ→ℚ):ℚ:=524288+(x 18-x 19)/2
def QY (x:ℕ→ℚ):ℚ:=x 17+x 15-x 19
def LV (x:ℕ→ℚ):ℚ:=x 15-2*x 19
def Azt (x:ℕ→ℚ):Prop:=
 4*x 6-2*x 5-3*x 4≤x 10+x 14-Nc x
def ufj (x:ℕ→ℚ):Prop:=
 4*(111*524288-57*x 14+66*(Nc x-524288)-52*x 10-95*QY x-
  260*(x 4+x 5)+260*x 6)+127*LV x≤0
def url (x:ℕ→ℚ):Prop:=
 Nc x+2*LV x≤x 10/2+QY x+x 14+2*x 6+2*(x 4+x 5)
def upy (x:ℕ→ℚ):Prop:=
 80*524288-80*x 14+60*(Nc x-524288)-40*x 10-60*QY x+
  15*LV x-200*(x 4+x 5)+176*x 6+16*x 5≤0
def uo1 (x:ℕ→ℚ):Prop:=
 40*524288-40*x 14+28*(Nc x-524288)-12*x 10-50*QY x+
  15*LV x-72*(x 4+x 5)+120*x 6≤0
def AfX (x:ℕ→ℚ):Prop:=
 44*(524288-x 14)+16*x 18-22*x 19≤
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DD2 (x:ℕ→ℚ):Prop where
 n0:terminalSmall.uhg x
 n1:terminalSmall.uhV x
 n3:terminalSmall.uhZ x
 p8:terminalSmall.uhN x
 p9:terminalSmall.uhl x
 Nh:terminalSmall.uhW x
 Ns:terminalSmall.uhP x
 Tb:terminalSmall.uhX x
 PE:terminalSmall.uhh x
 OY:terminalSmall.uhY x
 NI:terminalSmall.uhi x
 Ox:terminalSmall.uhj x
 Oa:terminalSmall.uhk x
 odd:2*x 18+1≤x 15
 first:terminalSmall.IZk x
 AHX:terminalSmall.LFZ x
 polar:terminalSmall.LG3 x
 s:Azt x
theorem FWk {x:ℕ→ℚ} (row:DD2 x):
  x 11-x 13-x 1+7/2-x 12/2≤0∨
   (terminalSmall.umR x∧terminalSmall.utU x∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0):=by
 have p8:=row.p8
 have Ns:=row.Ns
 have Tb:=row.Tb
 have Nh:=row.Nh
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 rcases row.AHX with c | c
 ·unfold terminalSmall.ut8 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.JiD at p
   exact Or.inl (by linarith only[c,p,Ns])
  ·refine Or.inr ⟨c,p,?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.CBI at f
    linarith only[Tb,f]
   ·unfold terminalSmall.CBJ at f
    linarith only[Nh,f]
end ProximityPrize.SubmissionBinaryLower.ucl
section
--site data common to all G. i=lowAllowance,b=uem.
namespace ugh
open ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure YC (i b v K r e w:ℤ):Prop where
 ii:0≤ i
 bi:b≤ i
 bn:0≤b
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 er:(r-e)%2=0
 rn:0≤r
 k: -i≤K
 so:4*v-3*i+b≤2*K-w
structure LG2 (P i b v kd r e w a G c:ℤ):Prop extends YC i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 O1:P∣2*(kd-r+w)
 Dro:P∣G
 cases:w≤r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2∧
  (G=P∨(2*P≤G∧2*G≤3*c)))
def APy (side:Bool) (j l:ℕ) (i b v K r e w G L a:ℤ):ℤ:=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ} {j l:ℕ} {side:Bool}
def O50 (l:ℕ) (G L t:ℤ):Prop:=
 (l=1→ -2≤L∧(L<0→t%4=2))∧
 (2≤l→32∣G∧t%4=0∧(0<G→ -G≤8*L))
theorem M2I (j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero=>decide
 | succ j ih=>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1∨(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem upK (j l:ℕ) (G h u d:ℤ)
  (j3:3≤j) (hl:l+3≤j∨(j=3∧l=1))
  (he:h=(2:ℤ)^l) (hg:(2:ℤ)^j∣G) (g8:8≤G)
  (dl: -(u % 2)≤d) (KG:24*(h*d)< -G):
  (8*(h*d)= -G∧G%3≠0∧(8*(h*u)≤9*G∨11*G≤8*(h*u)))∨
   (16*(h*d)= -G∧G%3≠0∧(16*(h*u)≤21*G∨23*G≤16*(h*u)))∨
   (h*d= -2∧(G=8∨G=16∨G=24∨G=32∨G=40)∧(h*u)%4=2):=by
 have hp:0<h:=by rw[he];positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d= -1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at KG ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain ⟨q,hq⟩:=hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
   <;>ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1∨(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq];ring
   have lo:1≤(2:ℤ)^k*q:=by
    by_contra! hn
    rw[eq] at g8
    have hh:=mul_nonpos_of_nonneg_of_nonpos (show 0≤8*h by positivity) (show (2:ℤ)^k*q≤0 by omega)
    omega
   have hi:(2:ℤ)^k*q<3:=by
    by_contra! hn
    have hh:=mul_le_mul_of_nonneg_left hn (show 0≤8*h by positivity)
    omega
   omega
  have BIa:G=8*h∨G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq];ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases BIa with gEq|gEq
  ·have K2:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,← pow_add]
    exact M2I _
   refine Or.inl ⟨by omega,K2,?_⟩
   rw[gEq]
   have hu:u≤9∨11≤u:=by omega
   rcases hu with hu | hu
   ·left;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have K2:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,← pow_add]
    exact M2I _
   refine Or.inr (Or.inl ⟨by omega,K2,?_⟩)
   rw[gEq]
   have hu:u≤21∨23≤u:=by omega
   rcases hu with hu | hu
   ·left;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right;nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem ICu {h t C G a w r i d1 L:ℤ}
  (hp:0<h) (Dro:2*h∣G) (hc:2*C≤r+i)
  (cn:0≤C) (K3:0≤d1) (an:0≤a) (hw:w-G+h≤ i)
  (log:h*(t-t%2)≤L)
  (order:min (a+2*G-w-r) (G+d1-C)≤h*t):
  G-L≤r+i:=by
 have XC:=mul_le_mul_of_nonneg_left (show t%2≤1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at XC
 have ht:h*t-h≤L:=by linarith only[log,XC]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨AVb,_⟩ | ⟨AVb,_⟩
 ·rw[AVb] at order
  linarith only[order,ht,hw,an]
 ·rw[AVb] at order
  by_cases ch:h≤C
  ·linarith only[order,ht,hc,K3,ch]
  ·obtain ⟨k,ke⟩:=Dro
   have te:2*k≤t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t≤2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke];ring
    omega
   have K4:2*k≤t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left K4 hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke];ring
   linarith only[hh,log,ee,hc,cn]
theorem upM (j l:ℕ) (G h u d z t:ℤ)
  (hl:l+3≤j∨(j=3∧l=1)) (he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G) (zd:(2:ℤ)^j∣z) (ord:h*u=z+t)
  (lo: -(u%2)≤d):O50 l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z:=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3≤j:=by omega
  have d32:(32:ℤ)∣G:=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z:=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he];exact pow_dvd_pow 2 l2) _
  refine ⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have ZU:=Int.le_of_dvd gp div
  have dp: -1≤d:=by omega
  have hp:0<h:=by rw[he];positivity
  linarith only[ZU,mul_le_mul_of_nonneg_left dp hp.le]
theorem H9v {h z u y d:ℤ} (hp:0<h) (zd:2*h∣z)
  (IyH:h*u=z+y) (log: -(u%2)≤d):
  -y≤h*d∨y≤h*d:=by
 obtain ⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,← mul_assoc,show h*2=2*h by ring,← ke];omega
 have hn: -h≤h*d:=by
  have d1: -1≤d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0≤d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k≤ -1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,← dy] at hh
   omega
  ·left
   have high:1≤u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,← dy] at hh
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
def uqt (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<292537000000
 ∧1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<297454000000
 ∧((x 20+x 5≤51000→7296*(x 20+x 22)+320*x 1≤450000000→0≤-92178417-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6→1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+61167*x 25<318857765592)∧
   (x 20+x 5≤51000→7296*(x 20+x 22)+600*x 1≤450000000→0≤-92178417-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6→(1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+106319*x 25<319587792477∧(1000000*x 1+2561506*x 4+1280667*x 5-1201541*x 6+259001*x 20+182159*x 22+332575*x 24+106598*x 25<319154238755∨600000000*x 1+1536915000*x 4+768406200*x 5-720930600*x 6-620941824*x 20-666589224*x 22+199549800*x 24<173678445486200))))∧
    (x 20+x 5≤80000→0≤801762586-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6→1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290994509660)∧
    (x 20+x 5≤80000→2702*x 20+600*x 1≤270000000→0≤801762586-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6→1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291915297844)∧
    (¬(x 20+x 5≤80000)∨¬(744*x 20+338*x 1≤150000000)∨¬(0≤229164944-x 1-764*z+744*x 20-702*x 4-702*x 5+2132*x 6+338*x 25)∨1000000*x 1+2369848*x 4+1184490*x 5-1106684*x 6-82920*z+159540*x 20+207140*x 25<292412000000∨1000000*x 1+2369848*x 4+1184490*x 5-1106684*x 6-82920*z-296500*x 20<263900000000)∧
    (¬(x 20+x 5≤80000)∨¬(2758*x 20+0*x 1≤19000000)∨¬(0≤765354734-x 1-2850*z+2758*x 20-2758*x 4-2758*x 5+8230*x 6)∨1000000*x 1+2285479*x 4+1142632*x 5-1063450*x 6-87573*z+165863*x 20<291215000000)∧
    (¬(x 20+x 5≤80000)∨¬(22*x 20+250*x 1≤89600000)∨¬(0≤352656704-x 1-1266*z+22*x 20-1194*x 4-1194*x 5+3468*x 6)∨1000000*x 1+2290298*x 4+1144856*x 5-1078707*x 6-91150*z+5786*x 20+125969*x 25<289542000000)
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open ube BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure EXy (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DD2 x
 hz:z≤x 8
 Ac6:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6
 Rl:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6
 cor:url x
 op1:uhL x z<293707
 op2:A0G x z<301874
 op3:A0H x z<299336
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure BAw (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 Nh:x 9+2≤x 1
 Ns:x 10+x 12+5≤2*x 1
 Tb:2*x 13+x 12+3≤2*x 1
 PE:x 13=x 15+2*x 16
 OY:x 19≤x 18
 NI:2*x 17+x 15+1≤x 8+x 9
 Ox:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 Oa:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 Ac6:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6
 Rl:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<299336
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<301874
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<293707
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem EXy.uii {x:ℕ→ℚ} {z:ℚ} (base:EXy x z):BAw x z:=by
 obtain ⟨row,hz,Ac6,Rl,cor,op1,op2,op3⟩:=base;unfold uhL at op1;unfold A0G at op2;unfold A0H at op3
 have AYr:=FWk row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh;unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE;unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox;unfold terminalSmall.uhk at Oa;unfold Azt Nc at s;unfold url Nc QY LV at cor;refine ⟨hz,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,by linarith only[Ox],Oa,odd,s,Ac6,Rl,cor,op3,op2,op1,?_,?_,?_,?_⟩;rcases AYr with cc|⟨c1,c2,c3⟩;linarith only[p9,Nh,PE,NI,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[p9,c1,c2,c3];rcases AYr with cc|⟨c1,c2,c3⟩;linarith only[p8,p9,Nh,PE,NI,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[Tb,PE,Ox,c1,c2,c3];rcases AYr with cc|⟨c1,c2,c3⟩;linarith only[p9,Nh,NI,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[Tb,PE,Ox,c1,c3,c2];rcases AYr with cc|⟨c1,c2,c3⟩
 linarith only[p9,Nh,Ns,PE,NI,Ox,odd,cc];unfold terminalSmall.umR at c1;unfold terminalSmall.utU at c2;linarith only[Tb,PE,Ox,Oa,c1,c3,c2]
structure OgZ (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  ABc:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)
structure OZu (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  ABc:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))
structure OUt (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  ABc:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure OZx (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  ABc:OgZ x z∨OZu x z
structure TFu (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  ABc:OZx x z∨OUt x z
end
end
section
structure LPr (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19000
 den:205200≤z
 Ay6:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 O1:x 1+(x 4+x 5)≤96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)≤342400
 Bjy:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 GWJ:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
structure AZj (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤20272
 high:x 6≤23200
 den:194350≤z
 Ay6:x 4+x 5+x 6≤24100
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 O1:x 1+(x 4+x 5)≤110229+z
 width:2*x 1+4*(x 4+x 5)<3*z+37100
 range:x 1+3*(x 4+x 5)≤348500
 Bjy:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤150000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<6*x 6+max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 GWJ:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
theorem LPr.B5W {x:ℕ→ℚ} {z:ℚ} (p:LPr x z) (h:0≤x 6):AZj x z:=
 ⟨p.low.trans (by norm_num),p.high.trans (by norm_num),le_trans (by norm_num) p.den,p.Ay6.trans (by norm_num),p.size,p.O1.trans (by linarith only),p.width.trans_le (by linarith only),p.range.trans (by norm_num),p.Bjy.trans (by linarith only),
  p.volume.trans (by norm_num),p.variation.trans_le (by have hm:0≤max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _);linarith only [h,hm]),p.GWJ⟩
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitFits60

section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.ucl
structure AMn (x:ℕ→ℚ) (z:ℚ):Prop where
 AAk:1000*x 1+1278*(2*x 4+x 5)≤317876000+1210*x 6
 AM3:1000*x 1+1275*(2*x 4+x 5)≤317986000+1200*x 6
 Azd:1000*x 1+1240*(2*x 4+x 5)≤318919000+1170*x 6
 AP7:1000*x 1+1266*(2*x 4+x 5)≤318269000+1186*x 6
 APS:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283796000000
 A5c:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<294189000000
 AZF:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<291180000000
 BSB:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<294264000000
 C56:620832000<2388*(x 4+x 5)+2796*z∨
  1000000*x 1+2221727*x 4+1110712*x 5-1106960*x 6-110208*z<284086000000
 AMo:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<287576000000
 AMw:1000000*x 1+2282276*x 4+1140995*x 5-1098913*x 6-99221*z<286427429033
 Asj:1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z<292338000000
 Fk7:1000000000*x 1+2162956550*x 4+1081324304*x 5-1060444453*x 6-119693993*z<281187331625229
 Epq:1000000000*x 1+2180103107*x 4+1089902431*x 5-1067054008*x 6-116554109*z<281901280816772
 DzX:1000000000*x 1+2153116917*x 4+1076402825*x 5-1056527788*x 6-121459358*z<280797530078447
 Fk8:1000000000*x 1+2284204530*x 4+1141979948*x 5-1092564959*x 6-97033757*z<287062979534445
 Bce:1000000000*x 1+2296185761*x 4+1147974292*x 5-1091807713*x 6-93796137*z<288093132136587
 Fk9:1000000000*x 1+2243885539*x 4+1121809193*x 5-1086307444*x 6-105626087*z<284621683574827
 CRF:1000000000*x 1+2301585446*x 4+1150674946*x 5-1097206117*x 6-94301310*z<287909382506373
 CWW:1000000000*x 1+2265398088*x 4+1132572233*x 5-1088071029*x 6-100251689*z<286112566532029
 Ibx:1000000000*x 1+2217752271*x 4+1108735930*x 5-1079455177*x 6-110836543*z<283286266470364
 BmK:1000000000*x 1+2114698258*x 4+1057182241*x 5-1057179431*x 6-128661867*z<279282170572596
 EGf:1000000000*x 1+2315311131*x 4+1157539917*x 5-1102288183*x 6-92839283*z<288390976874654
 OyS:1000000000*x 1+2369037243*x 4+1184419580*x 5-1086241128*x 6-77794137*z<294235185016875
 A5f:1000000000*x 1+2328900872*x 4+1164339822*x 5-1094513580*x 6-87363527*z<290289665983160
 Orw:1000000000*x 1+2363706156*x 4+1181748629*x 5-1094661132*x 6-80643541*z<292881430760135
 Orx:1000000000*x 1+2363133579*x 4+1181462872*x 5-1091613365*x 6-80027458*z<293181792628977
 BQn:1000000000*x 1+2343223058*x 4+1171501053*x 5-1109077426*x 6-88651028*z<289835530716541
 AEZ:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<286831205220
 ATI:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<280365753321
 AY1:1000000*x 1+2149203*x 4+1074423*x 5-1080019*x 6-124132*z<280249856898
 AhO:1000000*x 1+2170494*x 4+1085083*x 5-1059403*x 6-116374*z<281972834251
 AOL:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289807212049
 BTg:567090294<2372*(x 4+x 5)+2770*z∨
  1000000*x 1+2110680*x 4+1055170*x 5-1040835*x 6-129311*z<279269516336
 FkE:567090294<2372*(x 4+x 5)+2770*z∨
  1000000*x 1+2112604*x 4+1056116*x 5-1042144*x 6-129445*z<279117310784
 AfW:10000*x 1+12712*(2*x 4+x 5)≤3178092000+12117*x 6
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
