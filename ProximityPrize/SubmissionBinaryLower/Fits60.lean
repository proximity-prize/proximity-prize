import ProximityPrize.SubmissionBinaryLower.G48Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring



set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
abbrev Grows45:=Grows48
end
section
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | upper16m1 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | upper16m0 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | lower16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | lower16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | flat16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | flat16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree
end
section
def WallRows45 (_count:ℕ) (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop :=
 Grows45 degR zDen degK degU degY nLow nOne nThree ∨
  Prows45 degR zDen degK degU degY nLow nOne nThree ∨
  Erows45 degR zDen degK degU degY nLow nOne nThree
def WallRows_x45 (count:ℕ) (x:ℕ → ℚ):Prop :=
 WallRows45 count (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6)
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
 290397≤directObjective x z∨292469≤leadingObjective x z∨285609≤evenObjective47 x z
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
 1056*524288+128*(qDegree x-524288)≤120*x 10+1544*uDegree x-772*yDegree x+1872*(x 4+x 5)-2160*x 6 ∨
 (yDegree x≤3072 ∧ 48*524288+4*(qDegree x-524288)≤8*x 10+64*uDegree x+41*yDegree x+16*(x 4+x 5)-96*x 6) ∨
 (9344≤yDegree x ∧ 384*524288+48*(qDegree x-524288)≤44*x 10+568*uDegree x-516*yDegree x+88*(x 4+x 5)-792*x 6) ∨
 (3072≤yDegree x ∧ yDegree x≤9344 ∧ 48*524288+4*(qDegree x-524288)≤8*x 10+64*uDegree x-71*yDegree x+16*(x 4+x 5)-96*x 6+112*((8319+164*yDegree x)/256))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2 (row:0≤21*(x 10/2)+6*uDegree x-1*yDegree x-11*(qDegree x-x 14)-5*qDegree x+42*(x 4+x 5)-9*x 5-34*x 6+2*(x 8-z)+3*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f3 (row:0≤3*(x 10/2)+7*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+13*(x 4+x 5)-12*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh (row:0≤30*(x 10/2)+51*uDegree x-21*yDegree x-18*(qDegree x-x 14)-30*qDegree x+100*(x 4+x 5)-100*x 6):Bill x z
 | uhstd63 (row:0≤16*(x 10/2)+16*uDegree x-7*yDegree x-4*(qDegree x-x 14)-15*qDegree x+37*(x 4+x 5)+5*x 5-38*x 6+1*(x 8-z)):Bill x z
 | z3 (row:0≤146*(x 10/2)+52*uDegree x-18*yDegree x-50*(qDegree x-x 14)-72*qDegree x+396*(x 4+x 5)-124*x 5-196*x 6+4*(x 8-z)+36*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | u3lo63 (row:0≤8*(x 10/2)+5*uDegree x-4*yDegree x-5*(qDegree x-x 14)-3*qDegree x+24*(x 4+x 5)-7*x 5-15*x 6+1*(x 8-z)+2*((x 18-x 19)/2+yDegree x/4)+3*((x 18-x 19+yDegree x/4)/8)+6*((2097152+35*yDegree x)/96)):Bill x z
 | u3de64 (high:59920≤yDegree x) (row:0≤39*(x 10/2)+33*uDegree x-21*yDegree x-24*(qDegree x-x 14)-18*qDegree x+123*(x 4+x 5)-29*x 5-84*x 6+5*(x 8-z)+5*((x 18-x 19)/2+yDegree x/4)+24*((x 18-x 19+yDegree x/4)/8)+3*((262208+17*((x 18-x 19)/2))/8)):Bill x z
 | u3hi63 (high:63488≤yDegree x) (row:0≤21*(x 10/2)+16*uDegree x-21*yDegree x-14*(qDegree x-x 14)-6*qDegree x+65*(x 4+x 5)-17*x 5-44*x 6+2*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)+8*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | ll (row:0≤316*(x 10/2)+316*uDegree x-143*yDegree x-63*(qDegree x-x 14)-311*qDegree x+775*(x 4+x 5)+44*x 5-759*x 6+54*(x 8-z)):Bill x z
 | e8lo63 (row:0≤78*(x 10/2)+42*uDegree x-11*yDegree x-54*(qDegree x-x 14)-17*qDegree x+132*(x 4+x 5)+22*x 5-145*x 6+10*(x 8-z)+14*((x 18-x 19)/2+yDegree x/4)+3*x 7):Bill x z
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
  (pay:0≤21*k+6*(2*r+e)-1*e-11*(g-w)-5*g+42*i-9*b-34*v+5*d+2*(a-z0)+3*c):Bill x z:=by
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
theorem Account.zh (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤30*k+51*(2*r+e)-21*e-18*(g-w)-30*g+30*d+100*i-100*v):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uhstd63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤16*k+16*(2*r+e)-7*e-4*(g-w)-15*g+37*i+5*b-38*v+9*d+1*(a-z0)+6*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uhstd63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.z3 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤146*k+52*(2*r+e)-18*e-50*(g-w)-72*g+48*d+396*i-124*b-196*v+4*(a-z0)+36*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (pay:0≤8*k+5*(2*r+e)-4*e-5*(g-w)-3*g+24*i-7*b-15*v+2*d+1*(a-z0)+2*c+3*y+6*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn,fee]
theorem Account.u3de64 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:59920≤yDegree x) (fee:(8:ℚ)*j8≤262208+17*((x 18-x 19)/2))
  (pay:0≤39*k+33*(2*r+e)-21*e-24*(g-w)-18*g+123*i-29*b-84*v+9*d+5*(a-z0)+5*c+24*y+3*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3de64 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn,fee]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:63488≤yDegree x)
  (pay:0≤21*k+16*(2*r+e)-21*e-14*(g-w)-6*g+65*i-17*b-44*v+3*d+2*(a-z0)+1*c+8*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.ll (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤316*k+316*(2*r+e)-143*e-63*(g-w)-311*g+775*i+44*b-759*v+316*d+54*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.ll
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.e8lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 7)
  (pay:0≤78*k+42*(2*r+e)-11*e-54*(g-w)-17*g+132*i+22*b-145*v+17*d+10*(a-z0)+14*c+3*j8):Bill x z:=by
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
 1000000*x 1+2362333*x 4+1181086*x 5-1103926*x 6-82689*z+25066*x 7<284528000000
private theorem expense_cut_d0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤310710000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤312890000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 290397) (lead:leadingObjective x z < 292469) (even:evenObjective47 x z < 285609)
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
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | zh log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | z3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3de64 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | ll log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | e8lo63 log => unfold eighthGuard64 at e8gate;unfold qDegree uDegree yDegree at log;linarith only[e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩ <;> linarith [direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
private theorem expense_cut_d1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤310710000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤312890000+1145*x 6)
  (c:terminalSmall.Predicate33 x) (p:terminalSmall.Predicate35 x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 290397) (lead:leadingObjective x z < 292469) (even:evenObjective47 x z < 285609)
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
  | f2 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | f3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | zh log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | uhstd63 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | z3 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3lo63 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3de64 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | u3hi63 high log => unfold qDegree uDegree yDegree at log; unfold yDegree at high;linarith only[log,high,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | ll log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | e8lo63 log => unfold eighthGuard64 at e8gate;unfold qDegree uDegree yDegree at log;linarith only[e8gate,log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
  | d8 log => unfold qDegree uDegree yDegree at log;linarith only[log,direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
 ·unfold wall1RowII48 qDegree uDegree yDegree at h
  rcases h with a|⟨a,d⟩|⟨a,d⟩|⟨a,d,h⟩ <;> linarith [direct,lead,even,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]
theorem expense_cut {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤310710000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤312890000+1145*x 6)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z∨wall1RowII48 x):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases cut_disjunction row with cc | ⟨c,p,bb⟩
 ·exact expense_cut_d0 row hz short39 tight42 cc direct lead even e8gate log
 ·exact expense_cut_d1 row hz short39 tight42 c p bb direct lead even e8gate log
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
def EvenRow49 (A0 A1 V D0 U F W AA C0 JT:ℤ) (x:ℕ→ℚ) (z m db dt:ℚ):Prop:=
 2*(V*x 6-A0*(x 4+x 5)+A1*x 5)+2*(2*D0+U+W)*db+(2*D0+3*U-W)*dt ≤
  2*(D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+JT*m)
inductive EvenRows49 (x:ℕ→ℚ) (z db dt:ℚ):Prop where
 | s32Tiny {m:ℚ} (h0:64+4*(qDegree x-524288)≤ yDegree x)
   (pay:EvenRow49 46067 23035 21210 10655 7005 11670 10000 1443 2523 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s64Tiny {m:ℚ} (h0:128+4*(qDegree x-524288)≤ yDegree x)
   (pay:EvenRow49 45716 22860 21048 9924 7600 12696 10000 1432 2576 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s128Lower {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x≤2048) (h2:5*m≤4100+yDegree x)
   (pay:EvenRow49 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 6266 4578 6011 2968 2034 2093 2875 284 753 7104 x z m db dt):EvenRows49 x z db dt
 | s128Upper {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:2304≤ yDegree x) (h2:5*m≤500+3*yDegree x)
   (pay:EvenRow49 9671 4836 4447 2108 1597 2655 2122 262 547 2655 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt):EvenRows49 x z db dt
 | s128Mid {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:3584≤ yDegree x) (h2:100*m≤43000+59*yDegree x)
   (pay:EvenRow49 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt):EvenRows49 x z db dt
 | s128Big {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:4608≤ yDegree x)
   (pay:EvenRow49 1933 967 890 420 321 541 421 61 108 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 1965 886 1202 569 432 726 568 30 142 0 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s256One {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=512) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Two {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x-524288)=0) (h3:m≤128)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Three {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1536) (h2:(qDegree x-524288)=256) (h3:m≤480)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Four {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:m≤880)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Five {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2560) (h2:(qDegree x-524288)=512) (h3:m≤1600)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s256Big {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s512One {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s512Two {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x-524288)=0) (h3:m≤256)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s512Big {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 1933 967 890 425 316 527 423 61 109 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s1024One {m:ℚ} (h0:2048+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 2579 1289 1186 564 424 705 565 71 145 705 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt):EvenRows49 x z db dt
 | s1024Big {m:ℚ} (h0:2048+4*(qDegree x-524288)≤ yDegree x) (h1:4096≤ yDegree x)
   (pay:EvenRow49 1289 645 593 282 212 353 282 35 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
 | s2048Big {m:ℚ} (h0:4096+4*(qDegree x-524288)≤ yDegree x)
   (pay:EvenRow49 1295 647 590 283 212 353 282 0 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x):EvenRows49 x z db dt
end
section
open B6430Wall1R BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1310*(2*x 4+x 5)≤310710000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤312890000+1145*x 6
 cor:wall1Correction x
 op1:evenObjective47 x z<285609
 op2:leadingObjective x z<292469
 op3:directObjective x z<290397
def Core48.still (x:ℕ→ℚ) (z:ℚ):=(wall1RowI x∧lossE x∧Grows48 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19)
 (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)) ∨
  (wall1RowIII x∧lossEven72 x∧EvenRows49 x z 0 0)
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
 short39:1000*x 1+1310*(2*x 4+x 5)≤310710000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤312890000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<290397
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<292469
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<285609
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
 high:x 6≤17600
 den:212890≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤87400+z
 width:2*x 1+4*(x 4+x 5)<3*z
 range:x 1+3*(x 4+x 5)≤341000
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤117000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
