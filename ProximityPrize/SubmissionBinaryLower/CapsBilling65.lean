import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option linter.all false

section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
/- At level sixteen keep a second valuation inequality before discarding the motion. -/
def ledgerF65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤600496274*(nLow-nOne)+300248277*nOne-281846351*nThree+100000200*(degK/2)+132931248*degU-232930848*degY-48721459*(524288+zDen-degR)+31234555*(zDen+degY/4)+160425736*degY-89588448*(524288+zDen)+16708008*zDen+9382748*(-16)+1735250*(6*(4*zDen+degY)+2*max 0 (8*zDen+2*degK-4*degU-4*degR))
def ledgerA65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤488259969*(nLow-nOne)+244130124*nOne-229167493*nThree+100000200*(degK/2)+89395055*degU-54735020*degY-29262109*(524288+zDen-degR)+36387816*(zDen+degY/4)+50*degY-83726257*(524288+zDen)+18102465*zDen+7629055*(-16)+2651324*(2*zDen+degY/4)+3017074*(8*zDen+5*degY/2)
def ledgerP65 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop:=
 0≤560588055*(nLow-nOne)+280249196*nOne-263977135*nThree+100000200*(degK/2)+118268338*degU-218267938*degY-71822490*(524288+zDen-degR)+5514864*a65+17966444*(zDen+degY/4)+160792812*degY-57733685*(524288+zDen)+15812170*zDen+5450237*(-16)+3166738*(2*zDen+degY/4)+4405429*(4*zDen+5*degY/2+max 0 (8*zDen+2*degK-4*degU-4*degR))
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m1 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m0 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
inductive DirectCaps67 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def Predicate0 (x:ℕ → ℚ):Prop:=((x 4)≥(0:ℚ))
def Predicate1 (x:ℕ → ℚ):Prop:=((x 5)≥(0:ℚ))
def Predicate2 (x:ℕ → ℚ):Prop:=((x 6)≥(0:ℚ))
def Predicate3 (x:ℕ → ℚ):Prop:=((x 7)≥(0:ℚ))
def Predicate4 (x:ℕ → ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))≤(75001:ℚ))
def Predicate5 (x:ℕ → ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def Predicate6 (x:ℕ → ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def Predicate7 (x:ℕ → ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def Predicate8 (x:ℕ → ℚ):Prop:=((x 12)≥(0:ℚ))
def Predicate9 (x:ℕ → ℚ):Prop:=((x 8)≤(x 1))
def Predicate10 (x:ℕ → ℚ):Prop:=(((x 9)+(2:ℚ))≤(x 1))
def Predicate11 (x:ℕ → ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))≤((2:ℚ)*(x 1)))
def Predicate12 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))≤((2:ℚ)*(x 1)))
def Predicate13 (x:ℕ → ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def Predicate14 (x:ℕ → ℚ):Prop:=((x 19)≤(x 18))
def Predicate15 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))≤((x 8)+(x 9)))
def Predicate16 (x:ℕ → ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def Predicate17 (x:ℕ → ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))≤((9:ℚ)*(x 1)))
def Predicate18 (x:ℕ → ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))≤(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def Predicate20 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def Predicate24 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def Predicate30 (x:ℕ → ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))≤(0:ℚ))
def Predicate31 (x:ℕ → ℚ):Prop:=((x 16)≥(0:ℚ))
structure NativeRows (x:ℕ → ℚ):Prop where
 row0:Predicate0 x
 row1:Predicate1 x
 row2:Predicate2 x
 row3:Predicate3 x
 row4:Predicate4 x
 row5:Predicate5 x
 row6:Predicate6 x
 row7:Predicate7 x
 row8:Predicate8 x
 row9:Predicate9 x
 row10:Predicate10 x
 row11:Predicate11 x
 row12:Predicate12 x
 row13:Predicate13 x
 row14:Predicate14 x
 row15:Predicate15 x
 row16:Predicate16 x
 row17:Predicate17 x
 row18:Predicate18 x
 row30:Predicate30 x
 row31:Predicate31 x
def FirstPlaneUpper (x:ℕ → ℚ):Prop:=Predicate20 x∨Predicate24 x
def Predicate32 (x:ℕ→ℚ):=x 11≤ x 13+x 1-4
def Predicate33 (x:ℕ→ℚ):=x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x:ℕ→ℚ):=Predicate32 x∨Predicate33 x
def Predicate34 (x:ℕ→ℚ):Prop:=x 11≤ x 10
def Predicate35 (x:ℕ→ℚ):Prop:=x 11≤2*x 8+4*x 14
def PolarUpper (x:ℕ→ℚ):Prop:=Predicate34 x∨Predicate35 x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
def leadingObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def directObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def evenObjective47 (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def terminalPrices (x:ℕ → ℚ) (z:ℚ):Prop :=
 292863≤directObjective x z∨295072≤leadingObjective x z∨287844≤evenObjective47 x z
def qDegree (x:ℕ → ℚ):ℚ:=524288+(x 18-x 19)/2
def uDegree (x:ℕ → ℚ):ℚ:=x 17+x 15-x 19
def yDegree (x:ℕ → ℚ):ℚ:=x 15-2*x 19
def sRow (x:ℕ → ℚ):Prop :=
 4*x 6-2*x 5-3*x 4≤x 10+x 14-qDegree x
def smallRow (x:ℕ → ℚ):Prop :=
 8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
  2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)
def wall1RowI (x:ℕ → ℚ):Prop :=
 4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
  260*(x 4+x 5)+260*x 6)+127*yDegree x≤0
def wall1Correction (x:ℕ → ℚ):Prop :=
 qDegree x+2*yDegree x≤x 10/2+uDegree x+x 14+2*x 6+2*(x 4+x 5)
def wall1RowIII (x:ℕ → ℚ):Prop :=
 80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
  15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5≤0
def lossEven72 (x:ℕ → ℚ):Prop :=
 40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
  15*yDegree x-72*(x 4+x 5)+120*x 6≤0
def lossE (x:ℕ → ℚ):Prop :=
 44*(524288-x 14)+16*x 18-22*x 19 ≤
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DegreeRows (x:ℕ → ℚ):Prop where
 n0:terminalSmall.Predicate0 x
 n1:terminalSmall.Predicate1 x
 n3:terminalSmall.Predicate2 x
 p8:terminalSmall.Predicate8 x
 p9:terminalSmall.Predicate9 x
 p10:terminalSmall.Predicate10 x
 p11:terminalSmall.Predicate11 x
 p12:terminalSmall.Predicate12 x
 p13:terminalSmall.Predicate13 x
 p14:terminalSmall.Predicate14 x
 p15:terminalSmall.Predicate15 x
 p16:terminalSmall.Predicate16 x
 p17:terminalSmall.Predicate17 x
 odd:2*x 18+1≤x 15
 first:terminalSmall.FirstPlaneUpper x
 shifted:terminalSmall.ShiftedUpper x
 polar:terminalSmall.PolarUpper x
 s:sRow x
theorem cut_disjunction {x:ℕ → ℚ} (row:DegreeRows x) :
  x 11-x 13-x 1+7/2-x 12/2≤0 ∨
   (terminalSmall.Predicate33 x∧terminalSmall.Predicate35 x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0):=by
 have p8:=row.p8
 have p11:=row.p11
 have p12:=row.p12
 have p10:=row.p10
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 rcases row.shifted with c | c
 ·unfold terminalSmall.Predicate32 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate34 at p
   exact Or.inl (by linarith only[c,p,p11])
  ·refine Or.inr ⟨c,p, ?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.Predicate20 at f
    linarith only[p12,f]
   ·unfold terminalSmall.Predicate24 at f
    linarith only[p10,f]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Site (i b v K r e w:ℤ):Prop where
 ii:0 ≤ i
 bi:b ≤ i
 bn:0≤b
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 er:(r-e)%2=0
 rn:0 ≤ r
 k : -i≤K
 so:4*v-3*i+b≤2*K-w
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w≤ r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2 ∧
  (G=P∨(2*P≤ G∧2*G≤3*c)))
def gain (side:Bool) (j l:ℕ) (i b v K r e w G L a:ℤ):ℤ :=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ} {j l:ℕ} {side:Bool}
def Depth (l:ℕ) (G L t:ℤ):Prop :=
 (l=1 → -2≤ L∧(L<0 → t%4=2)) ∧
 (2≤ l → 32∣G∧t%4=0∧(0< G → -G≤8*L))
theorem pow_two_mod_three (j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero => decide
 | succ j ih =>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1∨(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem bad_log_of_powers (j l:ℕ) (G h u d:ℤ)
  (j3:3≤j) (hl:l+3≤j∨(j=3∧l=1))
  (he:h=(2:ℤ)^l) (hg:(2:ℤ)^j∣G) (g8:8≤G)
  (dl : -(u % 2)≤d) (bad:24*(h*d) < -G) :
  (8*(h*d) = -G∧G%3≠0∧(8*(h*u)≤9*G∨11*G≤8*(h*u))) ∨
   (16*(h*d) = -G∧G%3≠0∧(16*(h*u)≤21*G∨23*G≤16*(h*u))) ∨
   (h*d = -2∧(G=8∨G=16∨G=24∨G=32∨G=40)∧(h*u)%4=2):=by
 have hp:0<h:=by rw[he]; positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d = -1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at bad ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain ⟨q,hq⟩:=hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
   <;> ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1∨(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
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
  have branches:G=8*h∨G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases branches with gEq|gEq
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inl ⟨by omega,gmod, ?_⟩
   rw[gEq]
   have hu:u≤9∨11≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inr (Or.inl ⟨by omega,gmod, ?_⟩)
   rw[gEq]
   have hu:u≤21∨23≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem near_log_bound {h t C G a w r i d1 L:ℤ}
  (hp:0<h) (gdiv:2*h∣G) (hc:2*C ≤ r+i)
  (cn:0≤C) (d1n:0≤d1) (an:0≤a) (hw:w-G+h ≤ i)
  (log:h*(t-t%2)≤L)
  (order:min (a+2*G-w-r) (G+d1-C)≤h*t) :
  G-L ≤ r+i:=by
 have loss:=mul_le_mul_of_nonneg_left (show t%2≤1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at loss
 have ht:h*t-h≤L:=by linarith only[log,loss]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin,_⟩ | ⟨hmin,_⟩
 ·rw[hmin] at order
  linarith only[order,ht,hw,an]
 ·rw[hmin] at order
  by_cases ch:h≤C
  ·linarith only[order,ht,hc,d1n,ch]
  ·obtain ⟨k,ke⟩:=gdiv
   have te:2*k≤t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t≤2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke]; ring
    omega
   have te':2*k≤t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left te' hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke]; ring
   linarith only[hh,log,ee,hc,cn]
theorem depth_of_log (j l:ℕ) (G h u d z t:ℤ)
  (hl:l+3≤j∨(j=3∧l=1)) (he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G) (zd:(2:ℤ)^j∣z) (ord:h*u=z+t)
  (lo : -(u%2)≤ d):Depth l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3≤ j:=by omega
  have d32:(32:ℤ)∣G :=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he]; exact pow_dvd_pow 2 l2) _
  refine ⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have large:=Int.le_of_dvd gp div
  have dp : -1≤d:=by omega
  have hp:0<h:=by rw[he]; positivity
  linarith only[large,mul_le_mul_of_nonneg_left dp hp.le]
theorem away_log_bound {h z u y d:ℤ} (hp:0<h) (zd:2*h∣z)
  (ordEq:h*u=z+y) (log : -(u%2)≤d) :
  -y≤h*d∨y≤h*d:=by
 obtain ⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,← mul_assoc,show h*2=2*h by ring,← ke]; omega
 have hn : -h≤h*d:=by
  have d1 : -1≤d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0≤d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k ≤ -1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,← dy] at hh
   omega
  ·left
   have high:1≤u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,← dy] at hh
   omega
end AstraLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
def wall1RowII48 (x:ℕ → ℚ):Prop :=
 48*524288+4*(qDegree x-524288)+128≤8*x 10+64*uDegree x-39*yDegree x+96*(x 4+x 5)-96*x 6 ∨
 (yDegree x≤15744 ∧ 3*(96*524288+8*(qDegree x-524288)+512)≤3*(12*x 10+136*uDegree x-86*yDegree x+24*(x 4+x 5)-200*x 6)+56*(17408+1*yDegree x)) ∨
 (15808≤yDegree x ∧ 336*524288+36*(qDegree x-524288)+1792≤40*x 10+496*uDegree x-483*yDegree x+80*(x 4+x 5)-1152*x 6) ∨
 (yDegree x≤2560 ∧ 96*524288+8*(qDegree x-524288)+1024≤12*x 10+136*uDegree x+58*yDegree x+24*(x 4+x 5)-320*x 6) ∨
 (2560≤yDegree x ∧ yDegree x≤9344 ∧ 20*(96*524288+8*(qDegree x-524288)+1024)≤20*(12*x 10+136*uDegree x-142*yDegree x+24*(x 4+x 5)-192*x 6)+200*(0+11*yDegree x)) ∨
 (9344≤yDegree x ∧ yDegree x≤32768 ∧ 25*(2016*524288+296*(qDegree x-524288)+21504)≤25*(236*x 10+2912*uDegree x-3038*yDegree x+472*(x 4+x 5)-4096*x 6)+3048*(0+13*yDegree x)) ∨
 (32768≤yDegree x ∧ 96*524288+-8*(qDegree x-524288)+1024≤12*x 10+144*uDegree x-146*yDegree x+24*(x 4+x 5)-208*x 6) ∨
 (256≤yDegree x ∧ yDegree x≤5632 ∧ 2*(2016*524288+288*(qDegree x-524288)+43008)≤2*(228*x 10+2920*uDegree x-3028*yDegree x+3112*(x 4+x 5)-4088*x 6)+4048*(120+1*yDegree x)) ∨
 (5888≤yDegree x ∧ yDegree x≤6912 ∧ 20*(528*524288+76*(qDegree x-524288)+11264)≤20*(60*x 10+768*uDegree x-789*yDegree x+808*(x 4+x 5)-1080*x 6)+728*(0+9*yDegree x)) ∨
 (7168≤yDegree x ∧ 4464*524288+644*(qDegree x-524288)+95232≤504*x 10+6568*uDegree x-6799*yDegree x+6984*(x 4+x 5)-9168*x 6) ∨
 (512≤yDegree x ∧ yDegree x≤2560 ∧ 2*(720*524288+100*(qDegree x-524288)+30720)≤2*(80*x 10+1048*uDegree x-923*yDegree x+1128*(x 4+x 5)-1440*x 6)+808*(0+1*yDegree x)) ∨
 (3072≤yDegree x ∧ 1248*524288+168*(qDegree x-524288)+53248≤140*x 10+1824*uDegree x-1774*yDegree x+1752*(x 4+x 5)-2552*x 6) ∨
 (1024≤yDegree x ∧ yDegree x≤2048 ∧ 8*(576*524288+80*(qDegree x-524288)+49152)≤8*(64*x 10+840*uDegree x-740*yDegree x+128*(x 4+x 5)-1216*x 6)+720*(0+1*yDegree x)) ∨
 (3072≤yDegree x ∧ 816*524288+116*(qDegree x-524288)+69632≤92*x 10+1192*uDegree x-1235*yDegree x+184*(x 4+x 5)-1664*x 6) ∨
 (2048≤yDegree x ∧ 1776*524288+236*(qDegree x-524288)+303104≤200*x 10+2592*uDegree x-2681*yDegree x+400*(x 4+x 5)-3624*x 6)
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2 (row:0≤46*(x 10/2)+11*uDegree x-1*yDegree x-24*(qDegree x-x 14)-10*qDegree x+92*(x 4+x 5)-21*x 5-78*x 6+6*(x 8-z)+6*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f3 (row:0≤3*(x 10/2)+7*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+13*(x 4+x 5)-12*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhnilnew66 (row:0≤1*(x 10/2)+4*uDegree x-2*yDegree x-1*(qDegree x-x 14)-2*qDegree x+6*(x 4+x 5)-6*x 6):Bill x z
 | zhfirstnew66 (row:0≤81*(x 10/2)+102*uDegree x-41*yDegree x-48*(qDegree x-x 14)-61*qDegree x+190*(x 4+x 5)+45*x 5-222*x 6+7*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhlastnew66 (row:0≤174*(x 10/2)+150*uDegree x-67*yDegree x-32*(qDegree x-x 14)-161*qDegree x+412*(x 4+x 5)-392*x 6):Bill x z
 | zh4new66 (row:0≤4*(x 10/2)+6*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+15*(x 4+x 5)-3*x 5-12*x 6+1*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5plain67 (row:0≤34*(x 10/2)+58*uDegree x-24*yDegree x-21*(qDegree x-x 14)-34*qDegree x+117*(x 4+x 5)+1*x 5-112*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5ratio67 (row:0≤1016*(x 10/2)+656*uDegree x-256*yDegree x-288*(qDegree x-x 14)-708*qDegree x+2048*(x 4+x 5)+102*x 5-2024*x 6):Bill x z
 | zh5log67 (row:0≤590*(x 10/2)+1060*uDegree x-470*yDegree x-240*(qDegree x-x 14)-744*qDegree x+2048*(x 4+x 5)+73*x 5-2048*x 6):Bill x z
 | zh6new66 (row:0≤19*(x 10/2)+33*uDegree x-14*yDegree x-12*(qDegree x-x 14)-19*qDegree x+71*(x 4+x 5)-4*x 5-63*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uhstd63 (row:0≤108*(x 10/2)+100*uDegree x-45*yDegree x-20*(qDegree x-x 14)-104*qDegree x+267*(x 4+x 5)-252*x 6+8*(x 8-z)):Bill x z
 | z3low67 (row:0≤5*(x 10/2)+3*uDegree x-3*yDegree x-2*(qDegree x-x 14)-3*qDegree x+14*(x 4+x 5)-4*x 5-9*x 6+2*((x 18-x 19)/2+yDegree x/4)+4*((2097152+35*yDegree x)/96)):Bill x z
 | z3high67 (high:59920≤yDegree x) (row:0≤110*(x 10/2)+28*uDegree x-59*yDegree x-47*(qDegree x-x 14)-30*qDegree x+276*(x 4+x 5)-97*x 5-157*x 6+12*(x 8-z)+15*((x 18-x 19)/2+yDegree x/4)+23*x 20):Bill x z
 | u3lo63 (row:0≤32*(x 10/2)+26*uDegree x-23*yDegree x-20*(qDegree x-x 14)-16*qDegree x+99*(x 4+x 5)-25*x 5-69*x 6+1*(x 8-z)+8*((x 18-x 19)/2+yDegree x/4)+16*((x 18-x 19+yDegree x/4)/8)+34*((2097152+35*yDegree x)/96)):Bill x z
 | u3hi63 (high:59920≤yDegree x) (row:0≤10*(x 10/2)+11*uDegree x-19*yDegree x-6*(qDegree x-x 14)-5*qDegree x+34*(x 4+x 5)-7*x 5-24*x 6+2*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)+8*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | llone65 (row:0≤5*(x 10/2)+5*uDegree x-3*yDegree x-1*(qDegree x-x 14)-5*qDegree x+13*(x 4+x 5)-12*x 6):Bill x z
 | llshort68 (row:0≤26*(x 10/2)+26*uDegree x-12*yDegree x-5*(qDegree x-x 14)-26*qDegree x+61*(x 4+x 5)+5*x 5-62*x 6-104):Bill x z
 | lllow68 (high:512≤yDegree x ∧ yDegree x≤2048) (row:0≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+31*(x 4+x 5)+36*x 5-63*x 6-832+81*(yDegree x/2)):Bill x z
 | llhigh68 (high:2560≤yDegree x) (row:0≤27*(x 10/2)+27*uDegree x-50*yDegree x-5*(qDegree x-x 14)-27*qDegree x+32*(x 4+x 5)+37*x 5-65*x 6-864):Bill x z
 | llnarrow68 (high:1024≤yDegree x) (row:0≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+63*(x 4+x 5)+73*x 5-129*x 6-3392+142*1):Bill x z
 | llbroad68 (high:2048≤yDegree x) (row:0≤27*(x 10/2)+27*uDegree x-53*yDegree x-5*(qDegree x-x 14)-27*qDegree x+39*(x 4+x 5)+30*x 5-66*x 6-1728):Bill x z
 | e8lo63 (row:0≤266*(x 10/2)+123*uDegree x-29*yDegree x-184*(qDegree x-x 14)-48*qDegree x+450*(x 4+x 5)+49*x 5-464*x 6+34*(x 8-z)+51*((x 18-x 19)/2+yDegree x/4)+62*x 20):Bill x z
 | d8 (row:0≤3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ→ℚ) (z:ℚ) (i b v k r e w g a z0 c:ℤ):Prop where
 ii:(i:ℚ)≤x 4+x 5
 ib:(b:ℚ)=x 5
 iv:(v:ℚ)=x 6
 ik:2*(k:ℚ)=x 10
 ir:2*(r:ℚ)+e=uDegree x
 ie:(e:ℚ)=yDegree x
 iw:(w:ℚ)=x 14
 ig:(g:ℚ)=qDegree x
 ia:(a:ℚ)=x 8
 iz:(z0:ℚ)=z
 ic:4*(c:ℚ)≤2*(x 18-x 19)+yDegree x
variable {x:ℕ→ℚ} {z:ℚ} {i b v k r e w g a z0 c d y:ℤ}
theorem Account.sm (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤21*k+39*(2*r+e)-15*e-40*(g-w)+20*c+100*i-11*b-42*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.sp (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.f2 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤46*k+11*(2*r+e)-1*e-24*(g-w)-10*g+92*i-21*b-78*v+10*d+6*(a-z0)+6*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.f3 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤3*k+7*(2*r+e)-3*e-3*(g-w)-3*g+13*i-12*v+3*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f3
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zhnilnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤1*k+4*(2*r+e)-2*e-1*(g-w)-2*g+6*i-6*v+2*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhnilnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zhfirstnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤81*k+102*(2*r+e)-41*e-48*(g-w)-61*g+190*i+45*b-222*v+61*d+7*c+20*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhfirstnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zhlastnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤174*k+150*(2*r+e)-67*e-32*(g-w)-161*g+412*i-392*v+83*d+91*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhlastnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh4new66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤4*k+6*(2*r+e)-3*e-3*(g-w)-3*g+15*i-3*b-12*v+3*d+1*(a-z0)+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh4new66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zh5plain67 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤34*k+58*(2*r+e)-24*e-21*(g-w)-34*g+117*i+1*b-112*v+34*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5plain67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zh5ratio67 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤1016*k+656*(2*r+e)-256*e-288*(g-w)-708*g+2048*i+102*b-2024*v+400*d+308*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5ratio67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh5log67 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤590*k+1060*(2*r+e)-470*e-240*(g-w)-744*g+2048*i+73*b-2048*v+590*d+154*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5log67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh6new66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤19*k+33*(2*r+e)-14*e-12*(g-w)-19*g+71*i-4*b-63*v+19*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh6new66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uhstd63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤108*k+100*(2*r+e)-45*e-20*(g-w)-104*g+267*i-252*v+55*d+8*(a-z0)+52*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uhstd63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.z3low67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (pay:0≤5*k+3*(2*r+e)-3*e-2*(g-w)-3*g+14*i-4*b-9*v+2*d+2*c+4*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3low67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]

theorem Account.z3high67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (high:59920≤yDegree x) (fee:(j8:ℚ)≤x 20)
  (pay:0≤110*k+28*(2*r+e)-59*e-47*(g-w)-30*g+276*i-97*b-157*v+20*d+12*(a-z0)+15*c+23*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3high67 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (pay:0≤32*k+26*(2*r+e)-23*e-20*(g-w)-16*g+99*i-25*b-69*v+10*d+1*(a-z0)+8*c+16*y+34*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn,fee]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:59920≤yDegree x)
  (pay:0≤10*k+11*(2*r+e)-19*e-6*(g-w)-5*g+34*i-7*b-24*v+2*d+2*(a-z0)+1*c+8*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.llone65 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤5*k+5*(2*r+e)-3*e-1*(g-w)-5*g+13*i-12*v+5*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llone65
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.llshort68 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -4)
  (pay:0≤26*k+26*(2*r+e)-12*e-5*(g-w)-26*g+61*i+5*b-62*v+26*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llshort68
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.lllow68 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -32) (high:512≤yDegree x ∧ yDegree x≤2048) (fee:2*(jm:ℚ)≤yDegree x)
  (pay:0≤26*k+26*(2*r+e)-52*e-5*(g-w)-26*g+31*i+36*b-63*v+26*d+81*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.lllow68 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.llhigh68 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -32) (high:2560≤yDegree x)
  (pay:0≤27*k+27*(2*r+e)-50*e-5*(g-w)-27*g+32*i+37*b-65*v+27*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llhigh68 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.llnarrow68 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -64) (high:1024≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:0≤53*k+53*(2*r+e)-106*e-10*(g-w)-53*g+63*i+73*b-129*v+53*d+142*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llnarrow68 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.llbroad68 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -64) (high:2048≤yDegree x)
  (pay:0≤27*k+27*(2*r+e)-53*e-5*(g-w)-27*g+39*i+30*b-66*v+27*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llbroad68 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.e8lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 20)
  (pay:0≤266*k+123*(2*r+e)-29*e-184*(g-w)-48*g+450*i+49*b-464*v+48*d+34*(a-z0)+51*c+62*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
def eighthGuard64 (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<287008000000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open B6430Wall1R BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6
 cor:wall1Correction x
 op1:evenObjective47 x z<287844
 op2:leadingObjective x z<295072
 op3:directObjective x z<292863
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Plain53 (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<292863
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<295072
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<287844
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem Core48.plain53 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z):Plain53 x z:=by
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 unfold wall1Correction qDegree uDegree yDegree at cor
 refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p13,p15,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p9,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p8,p9,p10,p13,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c3,c2]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p11,p13,p15,p16,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,p17,c1,c3,c2]
structure Density53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  more:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)
structure Residual53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  more:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))
structure Geometric53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  more:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure Weighted53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  more:Density53 x z∨Residual53 x z
structure Exposure53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  more:Weighted53 x z∨Geometric53 x z
end
end
section
structure Fits60 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤18600
 high:x 6≤18750
 den:212890≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤89350+z
 width:2*x 1+4*(x 4+x 5)<3*z
 range:x 1+3*(x 4+x 5)≤341200
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4253000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤127550
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitFits60

section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
structure StableGuard63 (x:ℕ→ℚ) (z:ℚ):Prop where
 short41b:1000*x 1+1286*(2*x 4+x 5)≤312258000+1210*x 6
 short63:1000*x 1+1274*(2*x 4+x 5)≤312583000+1186*x 6
 cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000
 cross13:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<288177000000
 cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<285700000000
 cross18:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<288003000000
 crossCubic:637077270<2388*(x 4+x 5)+2796*z ∨
  1000000*x 1+2221765*x 4+1110745*x 5-1106906*x 6-110197*z<278910000000
 crossFour68:1000000*x 1+2297371*x 4+1148551*x 5-1120479*x 6-96623*z<282302000000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStableGuard63

section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem expense_cut_d0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 292863) (lead:leadingObjective x z < 295072) (even:evenObjective47 x z < 287844)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.crossFour68,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhnilnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhfirstnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zhlastnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh4new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh5plain67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh5ratio67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh5log67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh6new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[high,e8gate,log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llone65 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llshort68 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | lllow68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy.1,hy.2,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llhigh68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llnarrow68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | llbroad68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | e8lo63 log => unfold eighthGuard64 at e8gate;unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d⟩ <;> linarith [extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 292863) (lead:leadingObjective x z < 295072) (even:evenObjective47 x z < 287844)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):False:=by
 simp only [directObjective, leadingObjective, evenObjective47] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0; unfold terminalSmall.Predicate1 at n1; unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8; unfold terminalSmall.Predicate9 at p9; unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11; unfold terminalSmall.Predicate12 at p12; unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14; unfold terminalSmall.Predicate15 at p15; unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17; unfold sRow qDegree at s
 unfold terminalSmall.Predicate33 at c; unfold terminalSmall.Predicate35 at p
 rcases log with h|h
 ·cases h with
  | sm log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | sp log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.crossFour68,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhnilnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhfirstnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zhlastnew66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh4new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh5plain67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh5ratio67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh5log67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh6new66 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | z3low67 log => unfold qDegree uDegree yDegree at log;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | z3high67 high log => unfold qDegree uDegree yDegree at log;unfold yDegree at high;unfold eighthGuard64 at e8gate;linarith only[high,e8gate,log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llone65 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llshort68 log => unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | lllow68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy.1,hy.2,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llhigh68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llnarrow68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | llbroad68 hy log => unfold qDegree uDegree yDegree at log;unfold yDegree at hy;linarith only[hy,extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | e8lo63 log => unfold eighthGuard64 at e8gate;unfold qDegree uDegree yDegree at log;linarith only[extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d,h⟩|⟨a,d⟩|⟨a,d⟩ <;> linarith [extra65.short41b,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseCut65

section UnitEvenSmall1663
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}

theorem evenLow16_64 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  10916*v-10140*i-1116*b≤4635*kd+4046*r-5224*w-2965*e+747*(a-a%2)+1768*c+3281*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  have u20 : 0≤ (if 0<G then e else 0) := by clear * - en;split <;>omega
  by_contra! bad64
  have bad : 0≤ -1-((10140)*i+(-1116)*(-b)+(10916)*(-v)+(4635)*kd+(4046)*r+(2965)*(-e)+(5224)*(-w)+(747)*(2*(a/2))+(1768)*c+(3281)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u0,u11,u15,u17,u18,u19,u2,u20,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·linarith only[bad,hh1,hh2,hh3,u11,u17,u18,u2,u20,u3,u9]
     ·rcases lt_or_ge w (2) with hh4|hh4
      ·linarith only[bad,hh1,hh3,hh4,u11,u17,u18,u2,u20,u4,u9]
      ·linarith only[bad,hh0,hh4,u11,u15,u17,u2,u20,u3,u4,u6,u9]
    ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u18,u2,u20,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u20,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u19 : 0≤ (if 0<G then e else 0)-e ∧ 0≤ -((if 0<G then e else 0)-e) := by clear * - ge en;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((10140)*i+(-1116)*(-b)+(10916)*(-v)+(4635)*kd+(4046)*r+(2965)*(-e)+(5224)*(-w)+(747)*(2*(a/2))+(1768)*c+(3281)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u10,u20,u21,u23,u3,u4]
  ·rcases lt_or_ge ((kd-r+w)/8) (4) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge kd (14) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh4|hh4
      ·linarith only[hh2,hh4,u10,u14,u15,u2,u20,u23,u3,u4,u6,u9]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh2,hh3,hh4,hh5,u14,u15,u22,u23]
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·linarith only[hh0,hh2,hh4,hh6,u14,u15,u22,u23,u3,u4]
        ·linarith only[bad,hh0,hh1,hh2,hh5,hh6,u11,u14,u15,u16,u19,u2,u20,u23,u4]
     ·linarith only[bad,hh1,hh2,hh3,u0,u11,u13,u14,u15,u17,u19,u2,u20,u23,u6]
    ·rcases lt_or_ge (a/2) (1) with hh3|hh3
     ·rcases lt_or_ge kd (15) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh5|hh5
       ·rcases lt_or_ge v (1) with hh6|hh6
        ·rcases lt_or_ge r (13) with hh7|hh7
         ·linarith only[hh5,hh7,u10,u15,u2,u20,u23,u3,u4,u9]
         ·rcases lt_or_ge w (19) with hh8|hh8
          ·linarith only[bad,hh8,u0,u10,u11,u13,u17,u19,u2,u20,u23,u5,u9]
          ·rcases lt_or_ge ((r-e)/2) (7) with hh9|hh9
           ·rcases lt_or_ge kd (10) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·linarith only[hh10,hh11,hh8,u2,u3,u9]
             ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh12|hh12
              ·linarith only[bad,hh12,hh8,hh9,u11,u14,u15,u17,u19,u2,u3,u4,u9]
              ·linarith only[bad,hh11,hh12,hh3,hh6,hh7,hh9,u11,u14,u15,u16,u19,u2,u20,u23]
            ·linarith only[bad,hh10,hh5,hh6,hh9,u0,u11,u14,u15,u17,u19,u2,u6]
           ·linarith only[bad,hh3,hh6,hh9,u0,u11,u14,u16,u19,u2,u20,u23,u5,u9]
        ·linarith only[bad,hh5,hh6,u11,u13,u15,u17,u19,u2,u20,u23,u4,u5,u9]
       ·linarith only[hh2,hh3,hh4,hh5,u14,u15,u16,u20,u23,u5]
      ·linarith only[bad,hh1,hh3,hh4,u0,u11,u15,u16,u19,u2,u20,u21,u23,u5]
     ·rcases lt_or_ge a (3) with hh4|hh4
      ·rcases u12 with u12|u12
       ·rcases lt_or_ge kd (14) with hh6|hh6
        ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh7|hh7
         ·rcases lt_or_ge r (14) with hh8|hh8
          ·linarith only[hh3,hh7,hh8,u15,u16,u2,u20,u23,u3,u4,u9]
          ·linarith only[bad,hh3,hh4,hh7,hh8,u0,u11,u15,u19,u2,u20,u23,u5,u9]
         ·linarith only[hh2,hh4,hh6,hh7,u14,u15,u20,u23,u5]
        ·linarith only[bad,hh1,hh3,hh4,hh6,u0,u11,u12,u15,u19,u2,u20,u23,u5]
       ·linarith only[hh3,u12,u16]
      ·rcases lt_or_ge r (13) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u20,u22,u23,u5]
        ·rcases lt_or_ge w (24) with hh7|hh7
         ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh8|hh8
          ·linarith only[hh4,hh5,hh8,u15,u2,u20,u23,u3,u4,u9]
          ·linarith only[bad,hh2,hh3,hh6,hh7,hh8,u11,u14,u15,u19,u2,u4,u5]
         ·linarith only[hh5,hh7,u22,u23,u3,u4,u5]
       ·rcases lt_or_ge ((r-e)/2) (7) with hh6|hh6
        ·rcases lt_or_ge (a/2) (2) with hh7|hh7
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[hh4,hh6,hh9,u14,u15,u2,u20,u23,u3,u4,u6,u9]
           ·linarith only[bad,hh5,hh6,hh7,hh9,u0,u11,u12,u14,u15,u16,u19,u2,u20,u23]
          ·linarith only[hh4,u12]
         ·rcases lt_or_ge kd (14) with hh8|hh8
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[hh6,hh7,hh9,u14,u15,u16,u2,u20,u23,u3,u4,u6,u9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[hh10,hh5,hh6,hh8,hh9,u14,u15,u22,u23]
            ·rcases lt_or_ge w (25) with hh11|hh11
             ·linarith only[bad,hh10,hh11,hh5,hh6,hh7,hh9,u11,u14,u15,u19,u2,u4]
             ·linarith only[hh11,hh6,u14,u22,u23,u3,u4,u6]
          ·rcases u12 with u12|u12
           ·linarith only[bad,hh1,hh6,hh7,hh8,u0,u11,u12,u14,u15,u19,u2,u6]
           ·linarith only[hh4,u12]
        ·rcases lt_or_ge (a/2) (3) with hh7|hh7
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[bad,hh3,hh4,hh6,hh9,u11,u14,u15,u19,u2,u20,u23,u3,u5,u9]
           ·linarith only[bad,hh6,hh7,hh9,u0,u11,u12,u14,u15,u16,u19,u2,u20,u23,u5]
          ·linarith only[hh4,u12]
         ·rcases lt_or_ge kd (14) with hh8|hh8
          ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh9|hh9
           ·linarith only[bad,hh7,hh9,u11,u15,u16,u19,u2,u20,u23,u3,u4,u5,u9]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[hh10,hh6,hh8,hh9,u14,u15,u22,u23,u5]
            ·rcases lt_or_ge kd (13) with hh11|hh11
             ·linarith only[hh11,hh6,hh9,u14,u15,u22,u23,u3,u4,u5]
             ·linarith only[bad,hh1,hh10,hh11,hh6,u11,u14,u15,u16,u19,u2,u20,u23,u4,u5]
          ·rcases u12 with u12|u12
           ·linarith only[bad,hh1,hh7,hh8,u0,u11,u12,u15,u16,u19,u2,u20,u23,u5]
           ·linarith only[hh7,u12,u16]
   ·linarith only[bad,hh1,u0,u11,u15,u16,u19,u2,u20,u21,u22,u23,u4,u5]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤13905*y-12957*a-4482*(a%2)+1896*e+19125*i+20601*b-9876*v+13905*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((13905)*y+(-12957)*a+(-4482)*(a-2*(a/2))+(1896)*e+(19125)*i+(20601)*b+(-9876)*v+(13905)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh0|hh0
  ·linarith only[bad,hh0,u0,u12,u14,u16,u2,u3,u5,u7]
  ·linarith only[bad,hh0,u0,u11,u12,u14,u15,u2,u5,u7]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]

theorem evenHigh16_64 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  11065*v-10012*i-2040*b≤4823*kd+4468*r-5177*w-7857*e+359*(a-a%2)+1075*c+0*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u8 : 0≤ kd+i := by clear * - kn;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-2040)*(-b)+(11065)*(-v)+(4823)*kd+(4468)*r+(7857)*(-e)+(5177)*(-w)+(359)*(2*(a/2))+(1075)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u0,u11,u15,u17,u18,u19,u2,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh4|hh4
      ·linarith only[bad,hh4,u0,u11,u15,u17,u18,u2,u6,u8,u9]
      ·linarith only[hh1,hh2,hh3,hh4,u15,u2,u3,u9]
     ·rcases lt_or_ge kd (0) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh5|hh5
       ·linarith only[bad,hh3,hh5,u11,u15,u17,u2,u4,u6,u8,u9]
       ·linarith only[hh1,hh4,hh5,u15,u2,u3,u4,u9]
      ·linarith only[bad,hh0,hh3,hh4,u11,u15,u17,u2,u4,u6,u9]
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh0,hh2,hh3,u0,u11,u15,u17,u2,u6,u9]
     ·rcases lt_or_ge kd (2) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u17,u18,u2,u4,u6,u9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[bad,hh0,hh4,hh5,u0,u11,u13,u14,u15,u16,u2,u4,u6]
       ·linarith only[bad,hh0,hh3,hh5,u0,u11,u14,u15,u17,u2,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((10012)*i+(-2040)*(-b)+(11065)*(-v)+(4823)*kd+(4468)*r+(7857)*(-e)+(5177)*(-w)+(359)*(2*(a/2))+(1075)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge w (19) with hh0|hh0
  ·linarith only[bad,hh0,u0,u10,u11,u13,u17,u2,u20,u23,u6,u9]
  ·rcases lt_or_ge w (21) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·linarith only[hh1,hh2,u10,u14,u20,u23,u6]
    ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh3|hh3
     ·linarith only[bad,hh0,hh3,u11,u15,u17,u2,u3,u4,u6,u9]
     ·rcases lt_or_ge kd (10) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh4,hh5,u2,u3,u9]
       ·rcases lt_or_ge kd (9) with hh6|hh6
        ·linarith only[bad,hh2,hh3,hh6,u11,u14,u15,u17,u2,u3,u4,u9]
        ·linarith only[bad,hh1,hh2,hh5,hh6,u11,u14,u17,u2,u4,u6]
      ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·linarith only[bad,hh4,hh5,hh6,u0,u11,u13,u14,u15,u17,u2,u20,u23,u6]
        ·linarith only[bad,hh1,hh2,hh6,u0,u11,u13,u14,u15,u16,u2,u21,u4]
       ·linarith only[bad,hh1,hh5,u0,u11,u14,u16,u2,u20,u23,u4,u6,u9]
   ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u11,u15,u16,u2,u20,u23,u3,u4,u6,u9]
    ·rcases lt_or_ge r (11) with hh3|hh3
     ·linarith only[hh3,u10,u20,u21,u23,u3,u4]
     ·rcases lt_or_ge a (1) with hh4|hh4
      ·linarith only[bad,hh2,hh3,hh4,u0,u11,u13,u15,u17,u2,u20,u23,u6]
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·linarith only[bad,hh2,hh4,hh5,u0,u11,u15,u17,u2,u20,u21,u23,u6]
       ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u22,u23,u6]
         ·rcases lt_or_ge w (23) with hh8|hh8
          ·linarith only[bad,hh2,hh3,hh7,hh8,u11,u15,u17,u2,u4,u6]
          ·linarith only[hh6,hh8,u14,u22,u23,u3,u4,u6]
        ·rcases lt_or_ge (a/2) (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u16,u20,u23,u5]
         ·rcases u12 with u12|u12
          ·rcases lt_or_ge w (23) with hh9|hh9
           ·linarith only[bad,hh2,hh6,hh7,hh9,u0,u11,u12,u14,u15,u2,u5]
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases lt_or_ge r (13) with hh11|hh11
             ·linarith only[hh10,hh11,hh9,u22,u23,u5]
             ·rcases lt_or_ge (a/2) (2) with hh12|hh12
              ·linarith only[hh11,hh12,hh9,u16,u20,u23]
              ·rcases lt_or_ge kd (14) with hh13|hh13
               ·linarith only[hh10,hh11,hh13,hh2,u15,u22,u23,u5]
               ·rcases lt_or_ge w (24) with hh14|hh14
                ·linarith only[bad,hh11,hh12,hh13,hh14,u0,u11,u12,u2,u6]
                ·rcases lt_or_ge ((r-e)/2) (7) with hh15|hh15
                 ·linarith only[hh10,hh14,hh15,u14,u22,u23,u6]
                 ·linarith only[bad,hh15,hh2,u0,u11,u12,u14,u15,u16,u2,u20,u22,u23,u6]
            ·rcases lt_or_ge kd (13) with hh11|hh11
             ·linarith only[hh11,hh2,hh6,u14,u15,u22,u23,u3,u4,u5]
             ·rcases lt_or_ge w (25) with hh12|hh12
              ·linarith only[bad,hh10,hh11,hh12,hh6,u11,u12,u14,u16,u2,u20,u23,u6]
              ·linarith only[bad,hh10,hh11,hh12,u11,u12,u16,u2,u20,u22,u23,u6]
          ·linarith only[hh7,u12,u16]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤14467*y-14439*a-2154*(a%2)-47142*e+16665*i+26709*b-8514*v+14469*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u1 : 0≤ i-b := by clear * - bi;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u8 : 0≤ a := by clear * - an;omega
  have u9 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - iv ii av;omega
  have u10 : 0≤ a-v := by clear * - an iv ii av;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((14467)*y+(-14439)*a+(-2154)*(a-2*(a/2))+(-47142)*e+(16665)*i+(26709)*b+(-8514)*v+(14469)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (-1) with hh0|hh0
  ·linarith only[bad,hh0,u14,u16,u2,u3,u4,u6,u7,u8]
  ·rcases lt_or_ge y (2) with hh1|hh1
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh3|hh3
     ·linarith only[hh1,hh3,u14,u2,u3,u4,u7,u8]
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,hh2,hh4,u0,u12,u13,u16,u2,u3,u7]
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·rcases lt_or_ge ((y-e)/2) (0) with hh6|hh6
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·rcases lt_or_ge b (1) with hh8|hh8
          ·linarith only[hh3,hh6,hh7,hh8,u12,u13,u14,u3,u6]
          ·rcases lt_or_ge d (1) with hh9|hh9
           ·linarith only[hh3,hh5,hh8,hh9,u1,u12,u14,u3]
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·linarith only[hh10,hh6,hh8,hh9,u13,u14,u3,u4,u6,u8]
            ·linarith only[bad,hh10,hh5,hh6,hh7,u1,u11,u12,u13,u14,u16]
         ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh8|hh8
          ·linarith only[hh6,hh7,hh8,u13,u14,u2,u3,u4,u6,u8]
          ·linarith only[bad,hh6,hh8,u10,u11,u12,u13,u14,u16,u2,u6]
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·linarith only[hh3,hh4,hh5,hh6,hh7,u0,u1,u10,u13,u14]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·linarith only[hh1,hh7,hh8,hh9,u14,u2,u3,u8]
           ·linarith only[bad,hh5,hh9,u0,u11,u12,u14,u16,u2,u6]
          ·linarith only[bad,hh3,hh5,hh6,hh8,u10,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·linarith only[hh1,hh4,hh5,hh6,u11]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge ((y-e)/2) (0) with hh8|hh8
          ·linarith only[hh5,hh8,u11,u13,u3,u4,u6]
          ·rcases lt_or_ge d (2) with hh9|hh9
           ·rcases lt_or_ge b (1) with hh10|hh10
            ·linarith only[hh10,hh3,hh4,hh6,hh7,hh8,hh9,u13,u14,u4]
            ·linarith only[bad,hh10,hh3,hh6,hh7,hh8,u13,u14,u15,u4,u6]
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·linarith only[hh1,hh10,hh5,hh9,u14,u2,u3,u4]
            ·linarith only[bad,hh10,hh6,hh7,u11,u12,u14,u15,u2,u6]
         ·linarith only[hh1,hh4,hh7,u11,u3,u4]
    ·linarith only[hh1,hh2,u13,u5]
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·linarith only[hh1,hh2,u13,u6]
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh1,hh3,u0,u11,u12,u15,u2,u7]
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge y (4) with hh5|hh5
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u14,u2,u3,u7,u8]
        ·rcases lt_or_ge v (1) with hh7|hh7
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[bad,hh2,hh6,hh7,hh8,u0,u13,u14,u15,u2,u6]
          ·linarith only[hh3,hh4,hh5,hh8,u11,u15]
         ·linarith only[hh4,hh5,hh7,u10,u12]
       ·rcases lt_or_ge ((y-e)/2) (2) with hh6|hh6
        ·linarith only[hh5,hh6,u13,u6]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u12,u13,u15,u2,u6,u7]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[hh7,hh8,u15]
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh9|hh9
           ·linarith only[bad,hh4,hh7,hh8,hh9,u14,u2,u3,u6,u7]
           ·rcases lt_or_ge a (3) with hh10|hh10
            ·rcases u9 with u9|u9
             ·linarith only[bad,hh10,hh6,hh8,hh9,u0,u13,u14,u2,u6,u9]
             ·linarith only[hh7,u9]
            ·rcases lt_or_ge (a/2) (3) with hh11|hh11
             ·rcases lt_or_ge y (6) with hh12|hh12
              ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh13|hh13
               ·linarith only[hh10,hh12,hh13,hh4,u14,u2,u3,u7]
               ·linarith only[bad,hh12,hh13,u0,u11,u12,u14,u15,u2,u6]
              ·rcases u9 with u9|u9
               ·rcases lt_or_ge ((y-e)/2) (3) with hh14|hh14
                ·linarith only[hh12,hh14,u13,u6]
                ·rcases lt_or_ge (a/2) (2) with hh15|hh15
                 ·linarith only[bad,hh14,hh15,hh9,u0,u13,u14,u15,u2,u6,u9]
                 ·rcases lt_or_ge ((y-e)/2) (4) with hh16|hh16
                  ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh17|hh17
                   ·linarith only[hh15,hh16,hh17,hh4,u13,u14,u15,u2,u3,u6,u7]
                   ·linarith only[bad,hh14,hh15,hh17,u0,u11,u13,u14,u2,u6,u9]
                  ·linarith only[bad,hh11,hh16,u0,u13,u15,u2,u6,u7,u9]
               ·linarith only[hh10,u9]
             ·linarith only[bad,hh11,hh4,u11,u12,u15,u2,u6,u7]
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·linarith only[bad,hh0,hh2,hh4,hh5,u10,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge y (4) with hh6|hh6
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u2,u3,u4,u7]
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·linarith only[bad,hh2,hh4,hh7,hh8,u13,u14,u15,u2,u4,u6]
          ·linarith only[hh3,hh6,hh8,u11,u3,u4]
        ·rcases lt_or_ge ((y-e)/2) (2) with hh7|hh7
         ·linarith only[hh6,hh7,u13,u6]
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·linarith only[bad,hh4,hh7,hh8,u13,u15,u2,u4,u6,u7]
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh9|hh9
           ·linarith only[bad,hh8,hh9,u14,u15,u2,u3,u4,u6,u7]
           ·rcases lt_or_ge (a/2) (2) with hh10|hh10
            ·linarith only[bad,hh10,hh4,hh7,hh9,u13,u14,u15,u2,u4,u6]
            ·rcases lt_or_ge y (6) with hh11|hh11
             ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
              ·linarith only[hh10,hh11,hh12,u14,u15,u2,u3,u4,u7]
              ·linarith only[bad,hh10,hh12,hh4,hh7,u11,u13,u14,u2,u4,u6]
             ·rcases lt_or_ge ((y-e)/2) (3) with hh12|hh12
              ·linarith only[hh11,hh12,u13,u6]
              ·rcases lt_or_ge a (5) with hh13|hh13
               ·linarith only[bad,hh10,hh12,hh13,hh4,hh9,u13,u14,u2,u4,u6]
               ·rcases lt_or_ge ((y-e)/2) (4) with hh14|hh14
                ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh15|hh15
                 ·linarith only[hh13,hh14,hh15,u13,u14,u2,u3,u4,u6,u7]
                 ·linarith only[bad,hh13,hh15,hh4,u11,u14,u15,u2,u4,u6]
                ·linarith only[bad,hh14,hh4,u11,u13,u15,u2,u4,u6,u7]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]
end AstraLog6430
end UnitEvenSmall1663

section UnitCapsBilling65
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
section
theorem ec_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1308*(2*x 4+x 5)≤313142000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤315700000+1145*x 6)
  (extra65:StableGuard63 x z)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:DirectCaps67 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6) (x 8-z)):terminalPrices x z:=by
 by_contra paid
 unfold terminalPrices directObjective leadingObjective evenObjective47 at paid
 push Not at paid
 obtain ⟨di,le2,op⟩:=paid
 obtain ⟨guardA,guardB,c3,c13,c15,c18⟩:=extra65
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | linarith
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitCapsBilling65
