import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BPFix77a
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OB" => (by clear * - ;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def Id7 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=a+t-2*x3+y+ρ-2*τ/\0<=-a-t+2*x3-y-ρ+2*τ+1))/\
  ((0<=x3-2*x4/\0<=-x3+2*x4+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x3)\/(0<=-x3+2*x4))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
  ((0<=t-2*x6/\0<=-t+2*x6))/\
  ((0<=2*x1-τ/\0<=-2*x1+τ))/\
  ((0<=a-x0-2*x8/\0<=-a+x0+2*x8))/\
  ((0<=t-2*x6/\0<=-t+2*x6+1))/\
  ((0<=a-2*x8/\0<=-a+2*x8+1))
theorem Ol0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Id7 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OC hp
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have Vu:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f29:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have WH:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ZC:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have g1:(a%2)=a-2*(a/2):=OB
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Id7
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC ZO
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC RF
 .exact OC Uw
 .exact OC Vu
 .exact OC f29
 .exact OC WH
 .exact OC ZC
 .exact OC Pl
 .exact OC ALO
 .exact OC ANa
 .exact OC AT7
 .exact OC A2t
 .exact OC gdv
 .exact OC g1
 .exact OC g7
 .exact OC g9
def Id8 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=t-2*x4/\0<=-t+2*x4))/\
  ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
  ((0<=x5-2*x6/\0<=-x5+2*x6+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x5)\/(0<=-x5+2*x6))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=t-2*x4/\0<=-t+2*x4))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<=a+t-4*x6+y+ρ-2*τ/\0<=-a-t+4*x6-y-ρ+2*τ+3))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))
theorem Ol1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Id8 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=7-τ\/0<=τ-9\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=OD d pos
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have yQ:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC te
 have XJ:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Xc:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have qG:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have XW:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have A2t : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=OB
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g7:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=OB
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold Id8
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f8
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC RF
 .exact OC PA
 .exact OC Rm
 .exact OC yQ
 .exact OC XJ
 .exact OC Xc
 .exact OC qG
 .exact OC XW
 .exact OC Pl
 .exact OC ALO
 .exact OC A2t
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g3
 .exact OC g4
 .exact OC g7
 .exact OC g8
def Id9 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ))/\
  ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=t-2*x2/\0<=-t+2*x2))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
  ((0<=-2*x3+τ/\0<=2*x3-τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x2/\0<=-t+2*x2))/\
  ((0<=2*x3-τ/\0<=-2*x3+τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem Ol2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Id9 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.BFy OA
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have PA:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have WH:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC te
 have Pl : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have AZZ:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=OC dv
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Id9
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC RF
 .exact OC PA
 .exact OC Vu
 .exact OC WH
 .exact OC Pl
 .exact OC AZZ
 .exact OC ALO
 .exact OC ANa
 .exact OC AT7
 .exact OC A2t
 .exact OC gdv
 .exact OC g1
 .exact OC g2
def IeA (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=t-2*x2/\0<=-t+2*x2))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=2*x1-τ/\0<=-2*x1+τ))/\
  ((0<=4*x4-xC/\0<=-4*x4+xC))/\
  ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<=a-2*x5/\0<=-a+2*x5+1))
theorem Ol3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  IeA H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.BFy OA
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\0<=-(a-1):=OC sim
 have Xt:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC te
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold IeA
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f6
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC MQ
 .exact OC RF
 .exact OC Xt
 .exact OC AT7
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g6
def IeB (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x5/\0<=-t+2*x5))/\
  ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<=x6-2*x7/\0<=-x6+2*x7+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x6)\/(0<=-x6+2*x7))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x5/\0<=-t+2*x5))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x8-xC/\0<=-4*x8+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ+3))/\
  ((0<=-4*x8+τ/\0<=4*x8-τ+3))
theorem Ol4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  IeB H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have te:=info.floor.BFy OA
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=7-τ\/0<=τ-9\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ:0<=y/\0<=1-y:=OD yl yh
 have Ko:0<=-τ\/0<=-y:=OC yu
 have VQ:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=OD pos d
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have Zc:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC te
 have Xc:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have ZC:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f44:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sc:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AHX OA |>.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Pl : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.ByM OA; clear * - q0; by_contra! KG; apply q0 <;> omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have A2t : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.BFy OA;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=OB
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold IeB
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f8
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC ZO
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC VQ
 .exact OC Rm
 .exact OC XJ
 .exact OC Zc
 .exact OC Xc
 .exact OC ZC
 .exact OC f44
 .exact OC Sc
 .exact OC Pl
 .exact OC ALO
 .exact OC AT7
 .exact OC A2t
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g8
 .exact OC g9
def HWt (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<=xC))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=2*x1-xC/\0<=-2*x1+xC))
theorem LP3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWt H a i m t (a%2) (τ/2) (ρ/2) (a/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have RF:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 unfold HWt
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
 .exact OC f5
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC W8
 .exact OC MQ
 .exact OC Om
 .exact OC RF
 .exact OC gC
def HWu (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<=xC))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))
theorem LP4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWu H a i m t (a%2) (a/2) (τ/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have RF:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have Xt:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=OD d pos
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 unfold HWu
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC W8
 .exact OC MQ
 .exact OC Om
 .exact OC RF
 .exact OC Xt
 .exact OC gC
def HWv (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4))/\
  ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=xC-τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem LP5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWv H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have Uw:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=OC OJ
 have Xt:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have PA:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have BCD : 0<=1-τ\/0<= τ-3\/0<=(SB 1 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HWv
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Uw
 .exact OC Xt
 .exact OC PA
 .exact OC ALO
 .exact OC ANa
 .exact OC BCD
 .exact OC g1
 .exact OC g2
def HWw (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ):Prop:=
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=a-x0-2*x2/\0<=-a+x0+2*x2))/\
  ((0<=a-2*x2/\0<=-a+2*x2+1))
theorem LP6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWw H a i m t (a%2) (τ/2) (a/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=a-1/\0<=-(a-1):=OC sim
 have g1:(a%2)=a-2*(a/2):=OB
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HWw
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC W8
 .exact OC Om
 .exact OC g1
 .exact OC g3
def HWx (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+1))/\
  ((0<=-τ+1)\/(0<=τ-3)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=τ-1)\/(0<=-x0)\/(0<=8*a+20*ρ-8*τ-1))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
theorem LP7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
  HWx H a i m t (a%2) (a/2) (τ/2) (ρ/2) (SB 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have ZO:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 1 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 1 τ)-τ+1:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=1-τ\/0<=τ-3\/0<=(SB 1 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=y/\0<=1-y:=OD yl yh
 have MQ:0<=-τ\/0<=-y:=OC yu
 have Ko : 0<= τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have BZX:=s.ht;clear * - do0 BZX;omega
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=OD pos d
 have f29 : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Qb:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have gC : (SB 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 unfold HWx
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f3
 .exact OC f4
 .exact OC f5
 .exact OC f6
 .exact OC f7
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC ZO
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC OO
 .exact OC W8
 .exact OC MQ
 .exact OC Ko
 .exact OC Uw
 .exact OC f29
 .exact OC Qb
 .exact OC ALO
 .exact OC ANa
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
def Cp3:SK:=⟨11839362,5727531,393693,850122,107903,728414,426875⟩
theorem Ogs (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWt H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,MQ,Om,RF,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-11839363:=OC lY
 rcases RF with RF|RF|RF<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(rcases Om with Om|Om<;>linarith);linarith]);linarith;linarith]
theorem Og2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(SB 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+11839362:=by
 have hL:=Ogs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP3 s dv info OA)
 linarith only[hL]
theorem Ogt (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWu H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,MQ,Om,RF,Xt,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-5727532:=OC lY
 rcases Xt with Xt|⟨Xt,f25_1⟩<;>[(rcases RF with RF|RF|RF<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(rcases Om with Om|Om<;>linarith);linarith]);linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO ρ 1<;>linarith);linarith]);(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);linarith])])]);linarith]
theorem Og3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(SB 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+5727531:=by
 have hL:=Ogt _ _ _ _ _ _ _ _ _ _ _ _ _ (LP4 s dv info OA)
 linarith only[hL]
theorem Ogu (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:HWv H a i m t x0 x1 x2 xA xC y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0-728414*xA+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,MX,Mv,Qf,Rc,TZ,⟨W8,f18_1⟩,MQ,Ko,Uw,Xt,PA,⟨ALO,f111_1⟩,ANa,BCD,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0+728414*xA-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=OC lY
 rcases Uw with Uw|Uw<;>[(rcases Ko with Ko|Ko|Ko|Ko<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>linarith)])])])])]);linarith]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>[linarith;(rcases BCD with BCD|BCD|BCD<;>[linarith;(cases KO ρ 2<;>linarith);linarith])])]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[linarith;(cases KO x1 3<;>linarith)])])])])]);(cases KO ρ 1<;>linarith)]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[(cases KO ρ 0<;>linarith);linarith])])]);linarith])]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>[linarith;(rcases BCD with BCD|BCD|BCD<;>[linarith;(cases KO ρ 2<;>linarith);linarith])])])]
theorem Og4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(SB 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Ogu _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP5 s dv info OA)
 linarith only[hL]
theorem Ogv (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWw H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ-393693:=by
 obtain ⟨f9,MX,Mv,Qf,Rc,TZ,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ+393692:=OC lY
 linarith
theorem Og5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(SB 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-393693:=by
 have hL:=Ogv _ _ _ _ _ _ _ _ _ _ _ _ _ (LP6 s dv info OA)
 linarith only[hL]
theorem Ogw (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWx H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,_,OO,⟨W8,f18_1⟩,MQ,Ko,Uw,f29,Qb,⟨ALO,_⟩,ANa,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=OC lY
 rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 1<;>[(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(cases KO H 1<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);(rcases MQ with MQ|MQ<;>[linarith;(cases KO a 2<;>[(cases KO τ 1<;>linarith);(cases KO x1 1<;>linarith)])])]);(cases KO x1 1<;>linarith);linarith]);(rcases OO with OO|OO|OO<;>[linarith;(cases KO x3 1<;>[(cases KO t 1<;>linarith);linarith]);linarith])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases KO t 1<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO x1 2<;>[(cases KO x3 0<;>[(cases KO ρ (-1)<;>[linarith;(cases KO a 3<;>linarith)]);linarith]);(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith])]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO t 2<;>linarith)])])])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases KO t 1<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);linarith]);(cases KO t 1<;>linarith)])])]
theorem Og6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(SB 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+0:=by
 have hL:=Ogw _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP7 s dv info OA)
 linarith only[hL]
theorem Ors {j:ℕ} (OA:True):
 Brp ⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩ Cp3 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Og2 s div info OA
  norm_num [Cp3,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Og3 s div info OA
  norm_num [Cp3,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Og4 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cp3,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Og5 s div info OA
  norm_num [Cp3,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Og6 s div info OA
  norm_num [Cp3,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Oru {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cp3.total
  ((⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cp3
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cp3,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def Cp4:SK:=⟨11839362,5727531,393693,1250057,107903,38338,426875⟩
theorem Ogx (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWt H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-11839363:=OC lY
 linarith
theorem Og7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(SB 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+11839362:=by
 have hL:=Ogx _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP3 s dv info OA)
 linarith only[hL]
theorem Ogy (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWu H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,_,f7,f9,MX,⟨_,f11_1⟩,Mv,Qf,Rc,⟨_,f18_1⟩,_,_,RF,Xt,⟨_,gC_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-5727532:=OC lY
 rcases Xt with Xt|⟨Xt,f25_1⟩<;>[(rcases RF with RF|RF|RF<;>linarith);linarith]
theorem Og8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(SB 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+5727531:=by
 have hL:=Ogy _ _ _ _ _ _ _ _ _ _ _ _ _ (LP4 s dv info OA)
 linarith only[hL]
theorem Ogz (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:HWv H a i m t x0 x1 x2 xA xC y ρ τ φ):
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0-38338*xA+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,MX,Mv,Qf,Rc,TZ,⟨W8,f18_1⟩,MQ,Ko,Uw,Xt,PA,⟨ALO,f111_1⟩,ANa,_,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0+38338*xA-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=OC lY
 rcases Uw with Uw|Uw<;>[(rcases Ko with Ko|Ko|Ko|Ko<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>linarith)])])]);linarith]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>linarith)])])]);linarith]);(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>[(cases KO t 1<;>[(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>linarith)])]);linarith])]);(rcases Xt with ⟨Xt,f25_1⟩|⟨Xt,f25_1,f25_2⟩<;>[(cases KO t 1<;>[(rcases MQ with ⟨MQ,f19_1⟩|⟨MQ,f19_1⟩<;>linarith);(cases KO ρ 1<;>linarith)]);(cases KO ρ 1<;>linarith)])]
theorem Og9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(SB 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Ogz _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP5 s dv info OA)
 linarith only[hL]
theorem Og0 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:HWw H a i m t x0 x1 x2 xC y ρ τ φ):
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ-393693:=by
 obtain ⟨f9,MX,Mv,Qf,Rc,TZ,⟨_,f18_1⟩,_,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ+393692:=OC lY
 linarith
theorem OhA {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(SB 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-393693:=by
 have hL:=Og0 _ _ _ _ _ _ _ _ _ _ _ _ _ (LP6 s dv info OA)
 linarith only[hL]
theorem Og1 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:HWx H a i m t x0 x1 x2 x3 xC y ρ τ φ):
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨W8,f18_1⟩,MQ,Ko,Uw,f29,Qb,⟨ALO,_⟩,ANa,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,⟨_,g4_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=OC lY
 rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 1<;>[(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(cases KO H 1<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>linarith)]);(rcases MQ with MQ|MQ<;>[linarith;(cases KO a 2<;>[(cases KO τ 1<;>linarith);(cases KO x1 1<;>linarith)])])]);(cases KO x1 1<;>linarith);linarith]);(rcases OO with OO|OO|OO<;>[linarith;(cases KO x3 1<;>[(cases KO t 1<;>[linarith;(rcases Uw with Uw|Uw|Uw|⟨Uw,f23_1⟩<;>[linarith;(rcases MQ with MQ|MQ<;>[linarith;(cases KO xC 3<;>linarith)]);linarith;linarith])]);linarith]);linarith])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(cases KO t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO a 3<;>[linarith;(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>linarith)]);linarith])]);linarith]);linarith]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO t 2<;>linarith)])])])]);(rcases Ko with Ko|Ko|Ko<;>[linarith;(rcases MQ with MQ|MQ<;>[(cases KO t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases MQ with MQ|MQ<;>[(cases KO ρ 0<;>linarith);(cases KO t 1<;>linarith)])])]
theorem OhB {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:True):
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(SB 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+0:=by
 have hL:=Og1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LP7 s dv info OA)
 linarith only[hL]
theorem Ort {j:ℕ} (OA:True):
 Brp ⟨313471,1492232,0,-3823,-1692227,2115285,0⟩ Cp4 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Og7 s div info OA
  norm_num [Cp4,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Og8 s div info OA
  norm_num [Cp4,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Og9 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cp4,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=OhA s div info OA
  norm_num [Cp4,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OhB s div info OA
  norm_num [Cp4,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Orv {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cp4.total
  ((⟨313471,1492232,0,-3823,-1692227,2115285,0⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cp4
   4199995 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cp4,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def Cpv:SK:=⟨5761439,2880727,4477129,1015240,107903,728414,22467⟩
theorem ObX (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:Id8 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+2880727:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,OO,W8,⟨MQ,f19_1⟩,Ko,Om,RF,PA,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,⟨XJ,f33_1⟩,⟨Xc,f35_1⟩,qG,XW,Pl,⟨ALO,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-2880728:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Om with Om|Om|Om|Om<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO x1 2<;>[(cases KO x4 1<;>[(cases KO x5 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>linarith)])]);linarith]);(cases KO x6 1<;>[linarith;(cases KO x3 2<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x3 3<;>[linarith;(cases KO x1 5<;>[linarith;(cases KO x4 3<;>[linarith;(cases KO x5 7<;>[linarith;(cases KO ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases qG with qG|qG|qG|qG|qG|qG|qG|qG<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;(cases KO x1 1<;>[(cases KO x6 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);(cases KO x2 1<;>linarith)]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x2 1<;>linarith)])])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>linarith);linarith])]);(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x5 4<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])])]);(cases KO x3 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO xC 1<;>linarith)])]);(cases KO x4 1<;>linarith)]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x2 2<;>[(cases KO x3 1<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO τ 2<;>linarith)])])]);linarith])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x5 4<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])])])])]);(cases KO x3 0<;>[(rcases OO with OO|OO|OO<;>linarith);(cases KO x4 1<;>linarith)]);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 4<;>[linarith;(cases KO x5 3<;>[linarith;(cases KO xC 1<;>linarith)])])])]);(cases KO x5 4<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])]);linarith;linarith])]);(cases KO x1 1<;>[(cases KO x5 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);(cases KO x2 1<;>linarith)]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x2 1<;>linarith)])])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>linarith);linarith])]);(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x5 4<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])]);(cases KO x3 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO xC 1<;>linarith)])]);(cases KO x4 1<;>linarith)]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO x6 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO x2 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x5 4<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])])])]);(cases KO x3 0<;>[(rcases OO with OO|OO|OO<;>linarith);(cases KO x4 1<;>linarith)]);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 4<;>[linarith;(cases KO x5 3<;>[linarith;(cases KO x6 2<;>linarith)])])])]);(cases KO x5 4<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])]);linarith;linarith])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>linarith)]);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);linarith]);linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith;(cases KO x1 1<;>[(cases KO x6 0<;>[linarith;(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);(cases KO x2 1<;>linarith)]);(cases KO x3 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x2 1<;>linarith)])])])]);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>linarith);linarith])]);(cases KO x3 0<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])]);(cases KO x3 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO xC 1<;>linarith)])]);(cases KO x4 1<;>linarith)]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x5 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)]);(cases KO xC 1<;>[(cases KO x3 1<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO τ 2<;>linarith)])]);(cases KO τ 3<;>linarith)])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])])])]);(cases KO x3 0<;>[(rcases OO with OO|OO|OO<;>linarith);(cases KO x4 1<;>linarith)]);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 4<;>[linarith;(cases KO xC 1<;>linarith)])])]);(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])]);linarith;linarith])]);(cases KO t 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO ρ 0<;>linarith);(cases KO ρ 1<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>[(cases KO x6 0<;>[linarith;(cases KO x2 1<;>linarith)]);linarith]);(cases KO x2 3<;>[linarith;(cases KO x3 (-4)<;>[(cases KO x6 (-2)<;>[(rcases W8 with W8|W8|W8<;>linarith);linarith]);linarith])]);linarith])])]);(cases KO x1 1<;>[(cases KO x4 1<;>linarith);(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[(cases KO x2 1<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>[linarith;(cases KO t 2<;>[(cases KO x4 1<;>linarith);(cases KO x1 2<;>linarith)])]);linarith])]);(cases KO x3 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x4 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])]);(cases KO x3 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 1<;>[linarith;(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)])])]);(cases KO x4 1<;>linarith)]);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO ρ 0<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);(cases KO x2 2<;>[(cases KO x3 1<;>[linarith;(cases KO τ 2<;>linarith)]);(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>linarith);linarith])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x4 2<;>[linarith;(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);linarith;linarith])])]);(cases KO x1 4<;>[(cases KO t 4<;>linarith);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])])])])]);(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>[(cases KO x4 1<;>linarith);linarith]);(cases KO x2 3<;>[linarith;(cases KO t 2<;>[(cases KO x4 1<;>linarith);(cases KO x1 2<;>linarith)])]);linarith]);(cases KO x3 2<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 4<;>[linarith;(cases KO x6 2<;>linarith)])])]);(cases KO x1 4<;>[(cases KO t 4<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith);linarith]);(cases KO t 5<;>[(cases KO ρ (-1)<;>linarith);(cases KO x1 5<;>linarith)])])]);linarith;linarith])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO x1 2<;>[(cases KO x4 1<;>[(cases KO x5 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO ρ 0<;>linarith)])]);linarith]);(cases KO x6 1<;>[linarith;(cases KO x3 2<;>[linarith;(cases KO x4 2<;>[linarith;(cases KO x6 2<;>[linarith;(cases KO x3 3<;>[linarith;(cases KO x1 5<;>[linarith;(cases KO x4 3<;>[linarith;(cases KO x5 7<;>[linarith;(cases KO ρ (-5)<;>linarith)])])])])])])])])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;(cases KO x4 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO x5 4<;>linarith);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO x3 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO x5 4<;>linarith);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO x5 4<;>linarith);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])]);linarith;linarith])])])])]);(cases KO x2 1<;>[linarith;(rcases qG with qG|qG|qG|qG|qG|qG|qG|qG<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 0<;>[linarith;(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;(cases KO x4 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO x5 4<;>linarith);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO x6 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO x5 4<;>linarith);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x6 2<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 5<;>[linarith;(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])]);linarith;linarith])])])]);(cases KO t 1<;>[(cases KO x3 0<;>linarith);(cases KO x1 1<;>[linarith;(rcases Pl with Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl|Pl<;>[linarith;linarith;(cases KO x4 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO ρ (-1)<;>[linarith;(cases KO x3 2<;>linarith)]);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x1 2<;>[linarith;(cases KO t 3<;>[(cases KO x3 1<;>linarith);(cases KO x1 3<;>[linarith;(cases KO t 4<;>[(cases KO x4 2<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO ρ (-1)<;>[linarith;(cases KO x3 2<;>linarith)]);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])])])])])]);(cases KO x4 1<;>linarith);(cases KO x1 4<;>[linarith;(cases KO t 5<;>[(cases KO ρ (-1)<;>[linarith;(cases KO x3 2<;>linarith)]);(cases KO x1 5<;>[linarith;(cases KO t 6<;>[(cases KO x4 3<;>linarith);(cases KO x1 6<;>[linarith;(cases KO t 7<;>[linarith;(cases KO x1 7<;>[linarith;(cases KO t 8<;>linarith)])])])])])])]);linarith;linarith])])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 1<;>[(cases KO x6 0<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);linarith])]);(cases KO x4 1<;>[linarith;(cases KO x3 2<;>linarith)])]);linarith])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases qG with qG|qG|qG|qG|qG|qG|qG|qG<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 1<;>linarith)])])]
theorem Obs {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(SB 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+2880727:=by
 have hL:=ObX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Ol1 s dv info OA)
 linarith only[hL]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
