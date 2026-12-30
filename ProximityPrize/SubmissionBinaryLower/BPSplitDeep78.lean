import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BPSplice78
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPSPLIT78 {
private theorem bxTSplitDeep (a b:ℤ):a<b∨b≤a:=lt_or_ge a b
def bxHdeep0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop:=
  ((0≤ x0∧0≤-x0+1))∧
  ((0≤ a-x0))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ a))∧
  ((0≤ i))∧
  ((0≤ m))∧
  ((0≤-2*x1+τ∧0≤2*x1-τ))∧
  ((0≤-2*x2+ρ∧0≤2*x2-ρ+1))∧
  ((0≤ H+1))∧
  ((0≤8*a+20*ρ-8*τ+12))∧
  ((0≤ xC))∧
  ((0≤ xC-τ+2))∧
  ((0≤-τ+3)∨(0≤ τ-5)∨(0≤ xC-τ))∧
  ((0≤ y∧0≤-y+1))∧
  ((0≤-τ∧0≤-y)∨(0≤ τ-1∧0≤ y-1))∧
  ((0≤-τ)∨(0≤4*H+4*a+20*ρ-8*τ+16)∨(0≤-3*H+7*a+20*ρ-24*τ+13)∨(0≤5*a+20*ρ-40*τ+20))∧
  ((0≤ τ-1)∨(0≤7*a+20*ρ-8*τ+13))∧
  ((0≤-τ)∨(0≤7*a+20*ρ-8*τ)∨(0≤4*H+4*a+20*ρ-8*τ+16))∧
  ((0≤ a+t-2*x3+y+ρ-2*τ∧0≤-a-t+2*x3-y-ρ+2*τ+1))∧
  ((0≤ x3-2*x4∧0≤-x3+2*x4+1))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ a+t+y+ρ-2*τ)∨(0≤-a-t+2*x3-y-ρ+2*τ))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ x3)∨(0≤-x3+2*x4))∧
  ((0≤-τ+1)∨(0≤ τ-3)∨(0≤-t+1)∨(0≤ t-3)∨(0≤-a-y+3)∨(0≤ a+y-5)∨(0≤ ρ-1)∨(0≤-ρ-1)∨(0≤-y-1)∨(0≤ y-2))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ τ))∧
  ((0≤ a-2*x5+y+ρ-2*τ∧0≤-a+2*x5-y-ρ+2*τ))∧
  ((0≤ t-2*x6∧0≤-t+2*x6))∧
  ((0≤2*x1-τ∧0≤-2*x1+τ))∧
  ((0≤ a-x0-2*x8∧0≤-a+x0+2*x8))∧
  ((0≤ t-2*x6∧0≤-t+2*x6+1))∧
  ((0≤ a-2*x8∧0≤-a+2*x8+1))
theorem bxFdeep0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
  bxHdeep0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5 : 0≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0≤ a:=by clear * - ha;omega
 have f9 : 0≤ i:=by clear * - hn;omega
 have f10 : 0≤ m:=by clear * - mn;omega
 have f11 : 0≤ τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0≤ H+1:=by clear * - mh;omega
 have f14 : 0≤(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0≤3-τ∨0≤ τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0≤-τ∧0≤-y∨0≤ τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+16∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+13∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22 : 0≤ τ-1∨0≤(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23 : 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f27 : 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f29 : 0≤(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0≤1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f36 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤((a+y+ρ-2*τ+t)/2)∨0≤2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0≤1-τ∨0≤ τ-3∨0≤1-t∨0≤ t-3∨0≤3-a-y∨0≤ a+y-5∨0≤ ρ-1∨0≤-ρ-1∨0≤-y-1∨0≤ y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0≤ τ:=by exact s.ht
 have f113 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0≤ t-2*(t/2)∧0≤2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g7 : 0≤ t-2*(t/2)∧0≤1-(t-2*(t/2)):=by clear * -;omega
 have g9 : 0≤ a-2*(a/2)∧0≤1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f4;omega
 ·clear * - f5;omega
 ·clear * - f6;omega
 ·clear * - f7;omega
 ·clear * - f9;omega
 ·clear * - f10;omega
 ·clear * - f11;omega
 ·clear * - f12;omega
 ·clear * - f13;omega
 ·clear * - f14;omega
 ·clear * - f15;omega
 ·clear * - f16;omega
 ·clear * - f17;omega
 ·clear * - f19;omega
 ·clear * - f20;omega
 ·clear * - f21;omega
 ·clear * - f22;omega
 ·clear * - f23;omega
 ·clear * - f27;omega
 ·clear * - f29;omega
 ·clear * - f36;omega
 ·clear * - f37;omega
 ·clear * - f97;omega
 ·clear * - f111;omega
 ·clear * - f112;omega
 ·clear * - f113;omega
 ·clear * - f114;omega
 ·clear * - gdv;omega
 ·clear * - g1;omega
 ·clear * - g7;omega
 ·clear * - g9;omega
def bxHdeep1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) : Prop:=
  ((0≤-a+x0+2*x1∧0≤ a-x0-2*x1))∧
  ((0≤ x0∧0≤-x0+1))∧
  ((0≤ a-x0))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ a))∧
  ((0≤ τ))∧
  ((0≤ i))∧
  ((0≤ m))∧
  ((0≤-2*x2+τ∧0≤2*x2-τ))∧
  ((0≤ H+1))∧
  ((0≤8*a+20*ρ-8*τ+8))∧
  ((0≤ xC))∧
  ((0≤ xC-τ+2))∧
  ((0≤-τ+3)∨(0≤ τ-5)∨(0≤ xC-τ))∧
  ((0≤-τ+7)∨(0≤ τ-9)∨(0≤ xC-τ))∧
  ((0≤ y∧0≤-y+1))∧
  ((0≤-τ∧0≤-y)∨(0≤ τ-1∧0≤ y-1))∧
  ((0≤-τ)∨(0≤4*H+4*a+20*ρ-8*τ+12)∨(0≤-3*H+7*a+20*ρ-24*τ+11)∨(0≤5*a+20*ρ-40*τ+15))∧
  ((0≤ τ-1)∨(0≤7*a+20*ρ-8*τ+11))∧
  ((0≤8*a+20*ρ-8*τ+7)∨(0≤ H-a-1∧0≤ τ-1))∧
  ((0≤ a-2*x3+y+ρ-2*τ∧0≤-a+2*x3-y-ρ+2*τ))∧
  ((0≤ t-2*x4∧0≤-t+2*x4))∧
  ((0≤ a+t-2*x5+y+ρ-2*τ∧0≤-a-t+2*x5-y-ρ+2*τ+1))∧
  ((0≤ x5-2*x6∧0≤-x5+2*x6+1))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ a+t+y+ρ-2*τ)∨(0≤-a-t+2*x5-y-ρ+2*τ))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ x5)∨(0≤-x5+2*x6))∧
  ((0≤-τ+1)∨(0≤ τ-3)∨(0≤-t+1)∨(0≤ t-3)∨(0≤-a-y+3)∨(0≤ a+y-5)∨(0≤ ρ-1)∨(0≤-ρ-1)∨(0≤-y-1)∨(0≤ y-2))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ t-2*x4∧0≤-t+2*x4))∧
  ((0≤2*x2-τ∧0≤-2*x2+τ))∧
  ((0≤4*x7-xC∧0≤-4*x7+xC))∧
  ((0≤ a-x0-2*x1∧0≤-a+x0+2*x1))∧
  ((0≤ a-2*x1∧0≤-a+2*x1+1))∧
  ((0≤-2*x2+τ∧0≤2*x2-τ+1))∧
  ((0≤ a-2*x3+y+ρ-2*τ∧0≤-a+2*x3-y-ρ+2*τ+1))∧
  ((0≤ a+t-4*x6+y+ρ-2*τ∧0≤-a-t+4*x6-y-ρ+2*τ+3))∧
  ((0≤-4*x7+τ∧0≤4*x7-τ+3))
theorem bxFdeep1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
  bxHdeep1 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f3 : 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5 : 0≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0≤ a:=by clear * - ha;omega
 have f8 : 0≤ τ:=by clear * - ht;omega
 have f9 : 0≤ i:=by clear * - hn;omega
 have f10 : 0≤ m:=by clear * - mn;omega
 have f11 : 0≤ τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0≤ H+1:=by clear * - mh;omega
 have f14 : 0≤(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0≤3-τ∨0≤ τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0≤7-τ∨0≤ τ-9∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0≤-τ∧0≤-y∨0≤ τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+12∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f22 : 0≤ τ-1∨0≤(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f26 : 0≤(8*a+20*ρ-8*τ)+7∨0≤ H-a-1∧0≤ τ-1:=by clear * - d pos;omega
 have f31 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f32 : 0≤ t-2*(t/2)∧0≤-(t-2*(t/2)):=by clear * - te;omega
 have f33 : 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f35 : 0≤(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0≤1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f42 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤((a+y+ρ-2*τ+t)/2)∨0≤2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0≤1-τ∨0≤ τ-3∨0≤1-t∨0≤ t-3∨0≤3-a-y∨0≤ a+y-5∨0≤ ρ-1∨0≤-ρ-1∨0≤-y-1∨0≤ y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f114 : 0≤ t-2*(t/2)∧0≤2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0≤ a-2*(a/2)∧0≤1-(a-2*(a/2)):=by clear * -;omega
 have g3 : 0≤ τ-2*(τ/2)∧0≤1-(τ-2*(τ/2)):=by clear * -;omega
 have g4 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * -;omega
 have g7 : 0≤(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)∧0≤3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear * -;omega
 have g8 : 0≤ τ-4*(τ/4)∧0≤3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHdeep1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3;omega
 ·clear * - f4;omega
 ·clear * - f5;omega
 ·clear * - f6;omega
 ·clear * - f7;omega
 ·clear * - f8;omega
 ·clear * - f9;omega
 ·clear * - f10;omega
 ·clear * - f11;omega
 ·clear * - f13;omega
 ·clear * - f14;omega
 ·clear * - f15;omega
 ·clear * - f16;omega
 ·clear * - f17;omega
 ·clear * - f18;omega
 ·clear * - f19;omega
 ·clear * - f20;omega
 ·clear * - f21;omega
 ·clear * - f22;omega
 ·clear * - f26;omega
 ·clear * - f31;omega
 ·clear * - f32;omega
 ·clear * - f33;omega
 ·clear * - f35;omega
 ·clear * - f42;omega
 ·clear * - f43;omega
 ·clear * - f97;omega
 ·clear * - f111;omega
 ·clear * - f114;omega
 ·clear * - gdv;omega
 ·clear * - gC;omega
 ·clear * - g1;omega
 ·clear * - g2;omega
 ·clear * - g3;omega
 ·clear * - g4;omega
 ·clear * - g7;omega
 ·clear * - g8;omega
def bxHdeep2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) : Prop:=
  ((0≤-a+x0+2*x1∧0≤ a-x0-2*x1))∧
  ((0≤ x0∧0≤-x0+1))∧
  ((0≤ a-x0))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ a))∧
  ((0≤ i))∧
  ((0≤ m))∧
  ((0≤ H))∧
  ((0≤8*a+20*ρ-8*τ))∧
  ((0≤ xC))∧
  ((0≤ xC-τ+2))∧
  ((0≤-τ+3)∨(0≤ τ-5)∨(0≤ xC-τ))∧
  ((0≤ y∧0≤-y+1))∧
  ((0≤-τ∧0≤-y)∨(0≤ τ-1∧0≤ y-1))∧
  ((0≤-τ)∨(0≤4*H+4*a+20*ρ-8*τ-4)∨(0≤-3*H+7*a+20*ρ-24*τ+3)∨(0≤5*a+20*ρ-40*τ+5))∧
  ((0≤ τ-1)∨(0≤7*a+20*ρ-8*τ))∧
  ((0≤-a∧0≤-xA)∨(0≤ a-1∧0≤ xA-1∧0≤-xA+1))∧
  ((0≤-xA+1))∧
  ((0≤ t-2*x2∧0≤-t+2*x2))∧
  ((0≤-τ+1)∨(0≤ τ-3)∨(0≤-t+1)∨(0≤ t-3)∨(0≤-a-y+3)∨(0≤ a+y-5)∨(0≤ ρ-1)∨(0≤-ρ-1)∨(0≤-y-1)∨(0≤ y-2))∧
  ((0≤-2*x3+τ∧0≤2*x3-τ))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ τ))∧
  ((0≤ a-2*x4+y+ρ-2*τ∧0≤-a+2*x4-y-ρ+2*τ))∧
  ((0≤ t-2*x2∧0≤-t+2*x2))∧
  ((0≤2*x3-τ∧0≤-2*x3+τ))∧
  ((0≤ a-x0-2*x1∧0≤-a+x0+2*x1))∧
  ((0≤ a-2*x1∧0≤-a+2*x1+1))
theorem bxFdeep2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
  bxHdeep2 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)≤ a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f3 : 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5 : 0≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0≤ a:=by clear * - ha;omega
 have f9 : 0≤ i:=by clear * - hn;omega
 have f10 : 0≤ m:=by clear * - mn;omega
 have f13 : 0≤ H:=by clear * - mh;omega
 have f14 : 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0≤3-τ∨0≤ τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0≤-τ∧0≤-y∨0≤ τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22 : 0≤ τ-1∨0≤(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26 : 0≤-a∧0≤-(if (1:ℤ)≤ a then (1:ℤ) else 0)∨0≤ a-1∧0≤(if (1:ℤ)≤ a then (1:ℤ) else 0)-1∧0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27 : 0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f36 : 0≤ t-2*(t/2)∧0≤-(t-2*(t/2)):=by clear * - te;omega
 have f97 : 0≤1-τ∨0≤ τ-3∨0≤1-t∨0≤ t-3∨0≤3-a-y∨0≤ a+y-5∨0≤ ρ-1∨0≤-ρ-1∨0≤-y-1∨0≤ y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f110 : 0≤ τ-2*(τ/2)∧0≤2*(τ/2)-τ:=by clear * - dv;omega
 have f111 : 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0≤ τ:=by exact s.ht
 have f113 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0≤ t-2*(t/2)∧0≤2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0≤ a-2*(a/2)∧0≤1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3;omega
 ·clear * - f4;omega
 ·clear * - f5;omega
 ·clear * - f6;omega
 ·clear * - f7;omega
 ·clear * - f9;omega
 ·clear * - f10;omega
 ·clear * - f13;omega
 ·clear * - f14;omega
 ·clear * - f15;omega
 ·clear * - f16;omega
 ·clear * - f17;omega
 ·clear * - f19;omega
 ·clear * - f20;omega
 ·clear * - f21;omega
 ·clear * - f22;omega
 ·clear * - f26;omega
 ·clear * - f27;omega
 ·clear * - f36;omega
 ·clear * - f97;omega
 ·clear * - f110;omega
 ·clear * - f111;omega
 ·clear * - f112;omega
 ·clear * - f113;omega
 ·clear * - f114;omega
 ·clear * - gdv;omega
 ·clear * - g1;omega
 ·clear * - g2;omega
def bxHdeep3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop:=
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ i))∧
  ((0≤ m))∧
  ((0≤-2*x1+τ∧0≤2*x1-τ))∧
  ((0≤ H))∧
  ((0≤8*a+20*ρ-8*τ-16))∧
  ((0≤ xC))∧
  ((0≤ xC-τ+2))∧
  ((0≤ y∧0≤-y+1))∧
  ((0≤ a-1∧0≤-a+1))∧
  ((0≤ t-2*x2∧0≤-t+2*x2))∧
  ((0≤ a-2*x3+y+ρ-2*τ∧0≤-a+2*x3-y-ρ+2*τ))∧
  ((0≤2*x1-τ∧0≤-2*x1+τ))∧
  ((0≤4*x4-xC∧0≤-4*x4+xC))∧
  ((0≤ a-x0-2*x5∧0≤-a+x0+2*x5))∧
  ((0≤ a-2*x5∧0≤-a+2*x5+1))
theorem bxFdeep3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
  bxHdeep3 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f6 : 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f9 : 0≤ i:=by clear * - hn;omega
 have f10 : 0≤ m:=by clear * - mn;omega
 have f11 : 0≤ τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0≤ H:=by clear * - mh;omega
 have f14 : 0≤(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0≤ a-1∧0≤-(a-1):=by clear * - sim;omega
 have f25 : 0≤ t-2*(t/2)∧0≤-(t-2*(t/2)):=by clear * - te;omega
 have f113 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g6 : 0≤ a-2*(a/2)∧0≤1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f6;omega
 ·clear * - f9;omega
 ·clear * - f10;omega
 ·clear * - f11;omega
 ·clear * - f13;omega
 ·clear * - f14;omega
 ·clear * - f15;omega
 ·clear * - f16;omega
 ·clear * - f19;omega
 ·clear * - f22;omega
 ·clear * - f25;omega
 ·clear * - f113;omega
 ·clear * - gdv;omega
 ·clear * - gC;omega
 ·clear * - g1;omega
 ·clear * - g6;omega
def bxHdeep4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop:=
  ((0≤-a+x0+2*x1∧0≤ a-x0-2*x1))∧
  ((0≤ x0∧0≤-x0+1))∧
  ((0≤ a-x0))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ a))∧
  ((0≤ τ))∧
  ((0≤ i))∧
  ((0≤ m))∧
  ((0≤-2*x2+τ∧0≤2*x2-τ))∧
  ((0≤-2*x3+ρ∧0≤2*x3-ρ+1))∧
  ((0≤ H))∧
  ((0≤8*a+20*ρ-8*τ))∧
  ((0≤ xC))∧
  ((0≤ xC-τ+2))∧
  ((0≤-τ+3)∨(0≤ τ-5)∨(0≤ xC-τ))∧
  ((0≤-τ+7)∨(0≤ τ-9)∨(0≤ xC-τ))∧
  ((0≤ y∧0≤-y+1))∧
  ((0≤-τ)∨(0≤-y))∧
  ((0≤-τ)∨(0≤8*a+20*ρ-8*τ-1)∨(0≤-x0)∨(0≤-ρ-2∧0≤3*a-8*τ))∧
  ((0≤4*H+4*a-4*y+20*ρ-8*τ)∨(0≤-3*H+7*a+3*y+20*ρ-24*τ)∨(0≤5*a+5*y+20*ρ-40*τ))∧
  ((0≤ a-2*x4+y+ρ-2*τ∧0≤-a+2*x4-y-ρ+2*τ))∧
  ((0≤ t-2*x5∧0≤-t+2*x5))∧
  ((0≤ a+t-2*x6+y+ρ-2*τ∧0≤-a-t+2*x6-y-ρ+2*τ+1))∧
  ((0≤ x6-2*x7∧0≤-x6+2*x7+1))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ a+t+y+ρ-2*τ)∨(0≤-a-t+2*x6-y-ρ+2*τ))∧
  ((0≤-τ)∨(0≤-t-1)∨(0≤-a-ρ-6*τ+1)∨(0≤-4*a-3*y-4*ρ-2)∨(0≤-t+y-4*τ-1)∨(0≤-a-t-ρ-2*τ-1)∨(0≤ x6)∨(0≤-x6+2*x7))∧
  ((0≤-τ+1)∨(0≤ τ-3)∨(0≤-t+1)∨(0≤ t-3)∨(0≤-a-y+3)∨(0≤ a+y-5)∨(0≤ ρ-1)∨(0≤-ρ-1)∨(0≤-y-1)∨(0≤ y-2))∧
  ((0≤-H-a+2*t-y∧0≤ H+a-2*t+y))∧
  ((0≤ a-2*x4+y+ρ-2*τ∧0≤-a+2*x4-y-ρ+2*τ))∧
  ((0≤ t-2*x5∧0≤-t+2*x5))∧
  ((0≤2*x2-τ∧0≤-2*x2+τ))∧
  ((0≤4*x8-xC∧0≤-4*x8+xC))∧
  ((0≤ a-x0-2*x1∧0≤-a+x0+2*x1))∧
  ((0≤ a-2*x1∧0≤-a+2*x1+1))∧
  ((0≤-2*x3+ρ∧0≤2*x3-ρ+1))∧
  ((0≤ a+t-4*x7+y+ρ-2*τ∧0≤-a-t+4*x7-y-ρ+2*τ+3))∧
  ((0≤-4*x8+τ∧0≤4*x8-τ+3))
theorem bxFdeep4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
  bxHdeep4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f3 : 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0≤(a%2)∧0≤1-(a%2):=by omega
 have f5 : 0≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0≤ a:=by clear * - ha;omega
 have f8 : 0≤ τ:=by clear * - ht;omega
 have f9 : 0≤ i:=by clear * - hn;omega
 have f10 : 0≤ m:=by clear * - mn;omega
 have f11 : 0≤ τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0≤ H:=by clear * - mh;omega
 have f14 : 0≤(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0≤3-τ∨0≤ τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0≤7-τ∨0≤ τ-9∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0≤ y∧0≤1-y:=by clear * - yl yh;omega
 have f20 : 0≤-τ∨0≤-y:=by clear * - yu;omega
 have f24 : 0≤-τ∨0≤(8*a+20*ρ-8*τ)-1∨0≤-(a%2)∨0≤-ρ-2∧0≤3*a-8*τ:=by clear * - pos d;omega
 have f31 : 0≤(8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0≤(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0≤(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f34 : 0≤ t-2*(t/2)∧0≤-(t-2*(t/2)):=by clear * - te;omega
 have f35 : 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f37 : 0≤(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0≤1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f44 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤((a+y+ρ-2*τ+t)/2)∨0≤2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0≤1-τ∨0≤ τ-3∨0≤1-t∨0≤ t-3∨0≤3-a-y∨0≤ a+y-5∨0≤ ρ-1∨0≤-ρ-1∨0≤-y-1∨0≤ y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0≤2*t-a-H-y∧0≤ a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f113 : 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0≤ t-2*(t/2)∧0≤2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0≤ a-2*(a/2)∧0≤1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0≤ ρ-2*(ρ/2)∧0≤1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g8 : 0≤(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)∧0≤3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear * -;omega
 have g9 : 0≤ τ-4*(τ/4)∧0≤3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHdeep4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - f3;omega
 ·clear * - f4;omega
 ·clear * - f5;omega
 ·clear * - f6;omega
 ·clear * - f7;omega
 ·clear * - f8;omega
 ·clear * - f9;omega
 ·clear * - f10;omega
 ·clear * - f11;omega
 ·clear * - f12;omega
 ·clear * - f13;omega
 ·clear * - f14;omega
 ·clear * - f15;omega
 ·clear * - f16;omega
 ·clear * - f17;omega
 ·clear * - f18;omega
 ·clear * - f19;omega
 ·clear * - f20;omega
 ·clear * - f24;omega
 ·clear * - f31;omega
 ·clear * - f33;omega
 ·clear * - f34;omega
 ·clear * - f35;omega
 ·clear * - f37;omega
 ·clear * - f44;omega
 ·clear * - f45;omega
 ·clear * - f97;omega
 ·clear * - f111;omega
 ·clear * - f113;omega
 ·clear * - f114;omega
 ·clear * - gdv;omega
 ·clear * - gC;omega
 ·clear * - g1;omega
 ·clear * - g2;omega
 ·clear * - g4;omega
 ·clear * - g8;omega
 ·clear * - g9;omega
def bxRdeep0 : Rate:=⟨5761439,2880727,4477129,1015240,107903,728414,22467⟩
theorem bxLdeep3k0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHdeep0 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0≤2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+5761439:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f23,⟨f27,f27_1⟩,⟨f29,f29_1⟩,f36,f37,f97,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨f114,f114_1⟩,⟨gdv,_⟩,⟨g1,g1_1⟩,⟨g7,_⟩,⟨_,g9_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0≤-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-5761440:=by clear * - bad0;omega
 rcases f23 with f23|f23|f23<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>linarith);linarith]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x6 2<;>linarith)])]);linarith;linarith])])])]);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x6 2<;>linarith)]);linarith;linarith])])])])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x3 3<;>[(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x5 1<;>linarith)]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x4 2<;>[(cases bxTSplitDeep t 4<;>linarith);linarith]);linarith])])]);linarith;linarith])])])]);(cases bxTSplitDeep t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 0<;>[(rcases f17 with f17|f17|f17<;>linarith);linarith])]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>linarith);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x3 3<;>[(cases bxTSplitDeep x5 1<;>linarith);(cases bxTSplitDeep x4 2<;>linarith)])]);linarith;linarith])])])])])]);(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x6 2<;>linarith)]);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[(cases bxTSplitDeep x8 1<;>linarith);(cases bxTSplitDeep x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bxTSplitDeep x8 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x6 2<;>linarith)])])]);(cases bxTSplitDeep x2 1<;>[(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>linarith)]);linarith]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bxTSplitDeep x6 2<;>linarith);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[(cases bxTSplitDeep x8 1<;>linarith);(cases bxTSplitDeep x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith])])]);(cases bxTSplitDeep x8 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x6 2<;>linarith)])]);(cases bxTSplitDeep x2 1<;>[(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x5 0<;>linarith)]);linarith]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;linarith;linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bxTSplitDeep x3 3<;>[(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x5 1<;>linarith)]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x4 2<;>[(cases bxTSplitDeep t 4<;>linarith);linarith]);linarith])]);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>[(cases bxTSplitDeep x8 1<;>linarith);(cases bxTSplitDeep x3 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])])]);(cases bxTSplitDeep x8 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x3 3<;>[(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x5 1<;>linarith)]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x4 2<;>[(cases bxTSplitDeep t 4<;>linarith);linarith]);linarith])])])]);(cases bxTSplitDeep x2 1<;>[(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x5 0<;>linarith)]);linarith]);(cases bxTSplitDeep x2 0<;>[(cases bxTSplitDeep x6 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(cases bxTSplitDeep t 1<;>[(cases bxTSplitDeep x3 (-1)<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep x3 (-4)<;>linarith)]);linarith])])]);(cases bxTSplitDeep x4 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)])]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x8 2<;>[(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;(cases bxTSplitDeep x1 2<;>linarith);linarith;linarith;(cases bxTSplitDeep x8 1<;>linarith);linarith;linarith;linarith;linarith;linarith]);(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x3 3<;>[(cases bxTSplitDeep x5 1<;>linarith);(cases bxTSplitDeep x4 2<;>linarith)])])])])])])])]
theorem bxSdeep3k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
 0≤183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+5761439:=by
 have hL:=bxLdeep3k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep0 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bxHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0≤2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+2880727:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,f42,f43,f97,⟨f111,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0≤-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-2880728:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bxTSplitDeep x1 2<;>[(cases bxTSplitDeep x4 1<;>[(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep ρ 0<;>linarith)])]);linarith]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x3 2<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x3 3<;>[linarith;(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep x4 3<;>[linarith;(cases bxTSplitDeep x5 7<;>[linarith;(cases bxTSplitDeep ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);(cases bxTSplitDeep x2 1<;>linarith)]);(cases bxTSplitDeep x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x2 3<;>linarith);linarith])]);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x5 4<;>[linarith;(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep xC 1<;>linarith)])]);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep x2 2<;>[(cases bxTSplitDeep x3 1<;>[linarith;(cases bxTSplitDeep x5 2<;>[linarith;(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep τ 2<;>linarith)])])]);linarith])])]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x5 4<;>[linarith;(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep x5 3<;>[linarith;(cases bxTSplitDeep xC 1<;>linarith)])])])]);(cases bxTSplitDeep x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])]);linarith;linarith])]);(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);(cases bxTSplitDeep x2 1<;>linarith)]);(cases bxTSplitDeep x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x2 3<;>linarith);linarith])]);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x5 4<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep xC 1<;>linarith)])]);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x2 2<;>linarith)]);(cases bxTSplitDeep x2 1<;>linarith)]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x5 4<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep x5 3<;>[linarith;(cases bxTSplitDeep x6 2<;>linarith)])])])]);(cases bxTSplitDeep x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])]);linarith;linarith])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep ρ 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);(cases bxTSplitDeep x2 1<;>linarith)]);(cases bxTSplitDeep x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x2 3<;>linarith);linarith])]);(cases bxTSplitDeep x3 0<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep xC 1<;>linarith)])]);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bxTSplitDeep x5 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);(cases bxTSplitDeep xC 1<;>[(cases bxTSplitDeep x3 1<;>[linarith;(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep τ 2<;>linarith)])]);(cases bxTSplitDeep τ 3<;>linarith)])])]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep xC 1<;>linarith)])])]);(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])]);linarith;linarith])]);(cases bxTSplitDeep t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep ρ 0<;>linarith);(cases bxTSplitDeep ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>[(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)]);linarith]);(cases bxTSplitDeep x2 3<;>[linarith;(cases bxTSplitDeep x3 (-4)<;>[(cases bxTSplitDeep x6 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);linarith]);linarith])]);linarith])])]);(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep x4 1<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x2 3<;>[linarith;(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith)])]);linarith])]);(cases bxTSplitDeep x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])]);(cases bxTSplitDeep x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep x2 2<;>linarith)])])]);(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bxTSplitDeep x2 2<;>[(cases bxTSplitDeep x3 1<;>[linarith;(cases bxTSplitDeep τ 2<;>linarith)]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x2 3<;>linarith);linarith])])]);(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>linarith);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])])])])]);(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>[(cases bxTSplitDeep x4 1<;>linarith);linarith]);(cases bxTSplitDeep x2 3<;>[linarith;(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith)])]);linarith]);(cases bxTSplitDeep x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep x6 2<;>linarith)])])]);(cases bxTSplitDeep x1 4<;>[(cases bxTSplitDeep t 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 5<;>linarith)])])]);linarith;linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bxTSplitDeep x1 2<;>[(cases bxTSplitDeep x4 1<;>[(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep ρ 0<;>linarith)])]);linarith]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x3 2<;>[linarith;(cases bxTSplitDeep x4 2<;>[linarith;(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x3 3<;>[linarith;(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep x4 3<;>[linarith;(cases bxTSplitDeep x5 7<;>[linarith;(cases bxTSplitDeep ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bxTSplitDeep x2 1<;>[linarith;(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep t 1<;>[linarith;(cases bxTSplitDeep x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep x5 4<;>linarith);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x3 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep x5 4<;>linarith);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep x5 4<;>linarith);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])]);linarith;linarith])])])])]);(cases bxTSplitDeep x2 1<;>[linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bxTSplitDeep x5 0<;>[linarith;(cases bxTSplitDeep t 1<;>[linarith;(cases bxTSplitDeep x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep x5 4<;>linarith);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x6 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep x5 4<;>linarith);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x6 2<;>[linarith;(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[linarith;(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])]);linarith;linarith])])])]);(cases bxTSplitDeep t 1<;>[(cases bxTSplitDeep x3 0<;>linarith);(cases bxTSplitDeep x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)]);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep x3 1<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x4 2<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)]);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])])])])])]);(cases bxTSplitDeep x4 1<;>linarith);(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>[(cases bxTSplitDeep ρ (-1)<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)]);(cases bxTSplitDeep x1 5<;>[linarith;(cases bxTSplitDeep t 6<;>[(cases bxTSplitDeep x4 3<;>linarith);(cases bxTSplitDeep x1 6<;>[linarith;(cases bxTSplitDeep t 7<;>[linarith;(cases bxTSplitDeep x1 7<;>[linarith;(cases bxTSplitDeep t 8<;>linarith)])])])])])])]);linarith;linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bxTSplitDeep x5 1<;>[(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep ρ 0<;>linarith);linarith])]);(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bxTSplitDeep x4 1<;>linarith)])])]
theorem bxSdeep3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
 0≤183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+2880727:=by
 have hL:=bxLdeep3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep1 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) (hh:bxHdeep2 H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ) :
 0≤2533632*H+1466368*a+107903*i+22467*m-1015240*x0-728414*xA+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f36,f36_1⟩,f97,⟨f110,f110_1⟩,⟨f111,_⟩,f112,⟨f113,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0≤-2533632*H-1466368*a-107903*i-22467*m+1015240*x0+728414*xA-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bxTSplitDeep x1 1<;>[linarith;(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x2 1<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>linarith)])])])])])])])])]);linarith]);(cases bxTSplitDeep x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x3 1<;>linarith);(cases bxTSplitDeep x3 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bxTSplitDeep x3 3<;>linarith);linarith])]);linarith;(cases bxTSplitDeep x2 2<;>[linarith;(cases bxTSplitDeep ρ 0<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)])]);(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x3 2<;>linarith);linarith;linarith])]);(cases bxTSplitDeep ρ 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x3 2<;>linarith);linarith;linarith])])]);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep x2 2<;>[linarith;(cases bxTSplitDeep ρ 0<;>[linarith;(cases bxTSplitDeep x3 2<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x3 2<;>[(cases bxTSplitDeep x4 1<;>[(cases bxTSplitDeep x1 1<;>linarith);(cases bxTSplitDeep x1 2<;>[(cases bxTSplitDeep τ 2<;>linarith);linarith])]);linarith]);(cases bxTSplitDeep x3 3<;>linarith);linarith]);linarith;linarith;linarith])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bxTSplitDeep x1 1<;>[linarith;(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x2 1<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>[(cases bxTSplitDeep ρ (-1)<;>linarith);(cases bxTSplitDeep x1 3<;>[linarith;(cases bxTSplitDeep t 4<;>[linarith;(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep t 5<;>linarith)])])])])])])])])]);(cases bxTSplitDeep x2 1<;>[linarith;(cases bxTSplitDeep x3 1<;>[linarith;(cases bxTSplitDeep x4 1<;>[linarith;(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep x2 2<;>[linarith;(cases bxTSplitDeep ρ 0<;>[(cases bxTSplitDeep x2 3<;>linarith);linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bxTSplitDeep t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith);(cases bxTSplitDeep x1 1<;>[linarith;(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x2 1<;>linarith);(cases bxTSplitDeep x1 2<;>linarith)])])])]);linarith])]
theorem bxSdeep3k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
 0≤183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-728414*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bxLdeep3k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep2 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHdeep3 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0≤2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ-4477129:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,⟨f11,_⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,⟨f113,f113_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0≤-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ+4477128:=by clear * - bad0;omega
 cases bxTSplitDeep x2 1<;>[linarith;(cases bxTSplitDeep x3 0<;>[(cases bxTSplitDeep ρ 2<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep τ 2<;>[(cases bxTSplitDeep x1 1<;>linarith);linarith])])]
theorem bxSdeep3k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
 0≤183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-4477129:=by
 have hL:=bxLdeep3k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep3 s dv info lev)
 linarith only[hL]
theorem bxLdeep3k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHdeep4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0≤2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,_,⟨f19,f19_1⟩,f20,f24,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,f44,f45,f97,⟨f111,_⟩,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0≤-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[(cases bxTSplitDeep t 1<;>linarith);linarith;(cases bxTSplitDeep x6 0<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bxTSplitDeep t 1<;>linarith);(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep x0 1<;>[(rcases f20 with f20|f20<;>[linarith;(cases bxTSplitDeep a 1<;>linarith)]);(cases bxTSplitDeep t 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep a 1<;>linarith)])]);linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bxTSplitDeep t 1<;>linarith);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bxTSplitDeep t 1<;>linarith);linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bxTSplitDeep t 1<;>linarith);(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep x0 1<;>[(cases bxTSplitDeep a 1<;>linarith);(cases bxTSplitDeep t 1<;>linarith)])])]);(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep a 3<;>[(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bxTSplitDeep x4 0<;>linarith);linarith;linarith])]);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])]);(cases bxTSplitDeep t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])]);(cases bxTSplitDeep x4 0<;>[(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep τ 3<;>linarith)]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep τ 2<;>linarith)])]);(cases bxTSplitDeep t 3<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])]);(cases bxTSplitDeep x6 0<;>[linarith;(cases bxTSplitDeep a 3<;>[(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bxTSplitDeep x4 0<;>linarith);linarith;linarith])]);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])]);(cases bxTSplitDeep t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])]);(cases bxTSplitDeep x4 0<;>[(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep τ 3<;>linarith)]);(cases bxTSplitDeep x6 1<;>[linarith;(cases bxTSplitDeep x7 1<;>linarith)])]);(cases bxTSplitDeep t 3<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bxTSplitDeep t 1<;>linarith);linarith;(cases bxTSplitDeep x7 0<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[(cases bxTSplitDeep t 1<;>linarith);(cases bxTSplitDeep x0 1<;>[(rcases f20 with f20|f20<;>[linarith;(cases bxTSplitDeep a 1<;>linarith)]);(cases bxTSplitDeep t 1<;>linarith)]);(rcases f20 with f20|f20<;>[linarith;(cases bxTSplitDeep a 1<;>linarith)]);linarith])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bxTSplitDeep t 1<;>linarith);(cases bxTSplitDeep x7 0<;>[linarith;(cases bxTSplitDeep a 3<;>[(cases bxTSplitDeep x1 1<;>[(cases bxTSplitDeep t 1<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bxTSplitDeep x4 0<;>linarith);linarith;linarith])]);(cases bxTSplitDeep x4 0<;>[linarith;(cases bxTSplitDeep x2 1<;>linarith)])]);(cases bxTSplitDeep t 2<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])]);(cases bxTSplitDeep x4 0<;>[(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep τ 3<;>linarith)]);(cases bxTSplitDeep x7 1<;>[(cases bxTSplitDeep τ 2<;>linarith);linarith])]);(cases bxTSplitDeep t 3<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])]);(cases bxTSplitDeep t 1<;>[(cases bxTSplitDeep x3 1<;>[(cases bxTSplitDeep x4 (-1)<;>[(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep τ 3<;>linarith)]);(cases bxTSplitDeep x7 0<;>linarith)]);(cases bxTSplitDeep x2 3<;>[(rcases f17 with f17|f17|f17<;>[(cases bxTSplitDeep x2 2<;>[(cases bxTSplitDeep x7 0<;>linarith);linarith]);linarith;linarith]);(cases bxTSplitDeep x7 (-2)<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bxTSplitDeep x1 1<;>[(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bxTSplitDeep x5 1<;>linarith);linarith;linarith]);(cases bxTSplitDeep t 2<;>[(cases bxTSplitDeep x5 1<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bxTSplitDeep x1 2<;>linarith);(cases bxTSplitDeep x1 2<;>[(cases bxTSplitDeep x2 2<;>linarith);(cases bxTSplitDeep x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])]);linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])]);(cases bxTSplitDeep x4 0<;>[(cases bxTSplitDeep xC 1<;>[linarith;(cases bxTSplitDeep x2 2<;>linarith)]);(cases bxTSplitDeep x7 1<;>linarith)]);(cases bxTSplitDeep t 3<;>[linarith;(cases bxTSplitDeep x1 3<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep t 4<;>[(cases bxTSplitDeep x5 2<;>linarith);(cases bxTSplitDeep x1 4<;>linarith)])])]);(rcases f17 with f17|f17|f17<;>linarith);linarith;linarith;linarith])])])])])])]);(rcases f20 with f20|f20<;>[(cases bxTSplitDeep x7 1<;>[(cases bxTSplitDeep ρ 0<;>[linarith;(cases bxTSplitDeep x4 1<;>linarith)]);(cases bxTSplitDeep x3 0<;>[(cases bxTSplitDeep x4 2<;>[linarith;(cases bxTSplitDeep x5 2<;>[linarith;(cases bxTSplitDeep x7 2<;>[linarith;(cases bxTSplitDeep ρ (-2)<;>[(cases bxTSplitDeep x3 (-1)<;>[(cases bxTSplitDeep x1 4<;>[linarith;(cases bxTSplitDeep x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])]);(cases bxTSplitDeep t 1<;>[linarith;(cases bxTSplitDeep x1 1<;>[linarith;(cases bxTSplitDeep t 2<;>[linarith;(cases bxTSplitDeep x1 2<;>[linarith;(cases bxTSplitDeep t 3<;>linarith)])])])])]);(rcases f20 with f20|f20<;>[(cases bxTSplitDeep x5 1<;>[linarith;(cases bxTSplitDeep x3 0<;>[(cases bxTSplitDeep x4 2<;>linarith);linarith])]);(cases bxTSplitDeep t 1<;>linarith)])]
theorem bxSdeep3k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2≤ j) :
 0≤183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+0:=by
 have hL:=bxLdeep3k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep4 s dv info lev)
 linarith only[hL]
theorem bxCdeep0 {j:ℕ} (lev:2≤j) :
 uAC676 ⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩ bxRdeep0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bxSdeep3k0 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep3k1 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep3k2 s div info lev
  by_cases ap : (1:ℤ)≤ a <;> norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bxSdeep3k3 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bxSdeep3k4 s div info lev
  norm_num [bxRdeep0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEdeep0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bxRdeep0.total
  ((⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRdeep0
   3999978 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRdeep0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPSPLIT78 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
