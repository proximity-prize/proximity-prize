import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OB" => (by clear * - ;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def HZi (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=t-2*x2/\0<=-t+2*x2+1))/\
  ((0<=t-2*x2+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
  ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<=a-2*x5/\0<=-a+2*x5+1))
theorem LV7 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZi H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have ASJ:=info.floor.second OA
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+12:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have PA:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have Vu:0<=φ+t-2*(t/2):=OC ASJ
 have Z9:0<=φ+1:=OC ASJ
 have tH:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have AZL:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  exact OC hp0
 have g1:(a%2)=a-2*(a/2):=OB
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HZi
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC MQ
 .exact OC Ko
 .exact OC RF
 .exact OC Uw
 .exact OC PA
 .exact OC Vu
 .exact OC Z9
 .exact OC tH
 .exact OC AT7
 .exact OC AZL
 .exact OC g1
 .exact OC g6
def HZj (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=t-2*x5+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))
theorem LV8 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZj H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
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
 have Mv:0<=H+1:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)+8:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have VQ:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have PA:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=OD d pos
 have Vu:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=OC first
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have yQ:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have XJ:0<=φ+t-2*(t/2):=OC ASJ
 have Zc:0<=φ+1:=OC ASJ
 have Sc:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ADO : 0<=3-τ\/0<= τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have gdv:τ=2*(τ/2):=OC dv
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 unfold HZj
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC Uw
 .exact OC VQ
 .exact OC PA
 .exact OC Vu
 .exact OC Rm
 .exact OC yQ
 .exact OC XJ
 .exact OC Zc
 .exact OC Sc
 .exact OC ALO
 .exact OC ADO
 .exact OC gdv
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g5
 .exact OC g6
def HZk (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ))/\
  ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=-τ)\/(0<=H-a-1))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=t-2*x4/\0<=-t+2*x4+1))/\
  ((0<=t-2*x4+φ))/\
  ((0<=φ+1))/\
  ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
  ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=t-2*x4/\0<=-t+2*x4+1))/\
  ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))
theorem LV9 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZk H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have PA:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Z9:0<=(8*a+20*ρ-8*τ)-1\/0<=-τ\/0<=H-a-1:=OD pos d
 have Xc:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have WH:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ZC:0<=φ+t-2*(t/2):=OC ASJ
 have kG:0<=φ+1:=OC ASJ
 have tH:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have qG:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have ZE:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sp:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have gdv:τ=2*(τ/2):=OC dv
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=OB
 unfold HZk
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC MQ
 .exact OC Ko
 .exact OC Om
 .exact OC RF
 .exact OC PA
 .exact OC Vu
 .exact OC Z9
 .exact OC Xc
 .exact OC WH
 .exact OC ZC
 .exact OC kG
 .exact OC tH
 .exact OC qG
 .exact OC ZE
 .exact OC Sp
 .exact OC ALO
 .exact OC gdv
 .exact OC g1
 .exact OC g2
 .exact OC g5
 .exact OC g7
def HZl (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=4*x3-xC/\0<=-4*x3+xC))/\
  ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<=-4*x3+τ/\0<=4*x3-τ+3))/\
  ((0<=a-2*x4/\0<=-a+2*x4+1))
theorem LWA {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZl H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have ASJ:=info.floor.second OA
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\0<=-(a-1):=OC sim
 have Vu:0<=φ+1:=OC ASJ
 have kG:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have ADO : 0<=3-τ\/0<= τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g4:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HZl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f6
 .exact OC f9
 .exact OC MX
 .exact OC Pt
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC MQ
 .exact OC Ko
 .exact OC RF
 .exact OC Vu
 .exact OC kG
 .exact OC ALO
 .exact OC ANa
 .exact OC AT7
 .exact OC ADO
 .exact OC gC
 .exact OC g1
 .exact OC g4
 .exact OC g5
def HZm (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=t-2*x5+φ))/\
  ((0<=φ+1))/\
  ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))
theorem LWB {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZm H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ASJ:=info.floor.second OA
 have ze:=info.floor.Atv (by omega)
 unfold zz at ze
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
 have MQ:0<=y/\0<=1-y:=OD yl yh
 have Ko:0<=-τ\/0<=-y:=OC yu
 have VQ:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=OD pos d
 have Qb : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC ze
 have Zc:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have Xc:0<=φ+t-2*(t/2):=OC ASJ
 have WH:0<=φ+1:=OC ASJ
 have ZC:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Oy:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have AT7 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.Atv (by omega);unfold zz at xx;clear * - xx;omega
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold HZm
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC MQ
 .exact OC Ko
 .exact OC VQ
 .exact OC Qb
 .exact OC Rm
 .exact OC XJ
 .exact OC Zc
 .exact OC Xc
 .exact OC WH
 .exact OC ZC
 .exact OC Oy
 .exact OC ALO
 .exact OC AT7
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g5
 .exact OC g6
 .exact OC g8
def Cp9:SK:=⟨11839362,1850984,393693,611756,107903,38338,426875⟩
theorem Ol5 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:HZi H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+11839362:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,MX,_,Mv,Qf,_,_,⟨MQ,f19_1⟩,Ko,_,Uw,_,_,Z9,tH,_,AZL,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-11839363:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith);linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith)]);(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>linarith)])]
theorem OmF {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+11839362:=by
 have hL:=Ol5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV7 s dv info OA)
 linarith only[hL]
theorem Ol6 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:HZj H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ):
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+1850984:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,_,TZ,⟨MQ,f19_1⟩,Ko,Om,Uw,VQ,PA,Vu,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,Sc,⟨ALO,_⟩,ADO,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1850985:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO ρ (-1)<;>[(rcases VQ with VQ|VQ<;>[(cases KO x1 2<;>[linarith;(cases KO x5 1<;>[linarith;(rcases Vu with Vu|Vu|Vu|Vu|Vu|Vu|Vu<;>[(cases KO x3 (-1)<;>[(cases KO a 8<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])])]);(cases KO x0 1<;>linarith)]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith])])]);(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)])]);(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith])])]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO τ 2<;>[(cases KO x2 1<;>linarith);linarith])]);(cases KO x5 1<;>[linarith;(cases KO xC 1<;>[(cases KO H 1<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>linarith)]);(cases KO τ 3<;>[(cases KO H 1<;>[(cases KO x1 2<;>linarith);(cases KO x1 2<;>linarith)]);(cases KO x2 2<;>linarith)])])])]);(cases KO x2 1<;>linarith);linarith]);(cases KO x2 1<;>linarith);linarith;(rcases Om with Om|Om|Om|Om<;>linarith);linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x4 1<;>[(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>linarith);linarith]);linarith]);linarith]);(cases KO x2 1<;>linarith);linarith])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x5 2<;>[(cases KO x1 2<;>[(cases KO t 2<;>linarith);(cases KO x3 0<;>linarith)]);(cases KO ρ (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>[(cases KO x2 2<;>[(cases KO x5 3<;>linarith);linarith]);linarith;(cases KO x2 2<;>[(cases KO x5 3<;>linarith);linarith])]);linarith])])]);(cases KO x2 1<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO φ 2<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>[(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>[linarith;(cases KO φ 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)]);(cases KO x5 2<;>[(cases KO H 4<;>linarith);linarith])])]);(cases KO H 2<;>linarith)])])]);linarith])]);(cases KO ρ 1<;>linarith)])])]);(cases KO x2 1<;>linarith);linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x4 1<;>[(cases KO x5 2<;>[(cases KO x3 0<;>linarith);(cases KO x1 2<;>[linarith;(cases KO ρ (-1)<;>linarith)])]);linarith])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x3 0<;>[(cases KO x1 2<;>[linarith;(cases KO x5 3<;>linarith)]);linarith])]);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>[linarith;(cases KO φ 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>linarith)]);(cases KO x5 2<;>[(cases KO H 4<;>linarith);linarith])])]);(cases KO t 3<;>linarith)])]);linarith])]);(cases KO x2 1<;>linarith);linarith;linarith;(cases KO x2 1<;>linarith)])])]
theorem OmG {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+1850984:=by
 have hL:=Ol6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV8 s dv info OA)
 linarith only[hL]
theorem Ol7 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:HZk H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ):
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0-38338*xA+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,_,_,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,Z9,⟨Xc,f35_1⟩,⟨WH,f36_1⟩,ZC,kG,⟨tH,f39_1⟩,⟨qG,_⟩,ZE,Sp,⟨ALO,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,⟨_,g7_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0+38338*xA-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(cases KO t 1<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x4 0<;>linarith);linarith]);(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>linarith)]);(cases KO t 2<;>[(cases KO x3 1<;>linarith);(cases KO x1 2<;>[(cases KO x4 1<;>linarith);(cases KO t 3<;>[(cases KO x4 1<;>linarith);(cases KO x1 3<;>linarith)])])])])])]);(rcases Z9 with Z9|Z9|Z9<;>[(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 0<;>[linarith;(cases KO ρ 1<;>linarith)]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO ρ 1<;>linarith);linarith;linarith;linarith;linarith])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 1<;>[linarith;(cases KO x6 2<;>[(cases KO x5 1<;>[(cases KO x3 0<;>linarith);linarith]);(cases KO x1 1<;>[linarith;(cases KO x2 1<;>linarith)])])]);linarith;linarith;linarith;linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO x5 2<;>linarith)])]);linarith;linarith;linarith;linarith])])]);linarith;linarith]);linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[(cases KO x4 1<;>linarith);linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[(cases KO x5 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);linarith;linarith;linarith;linarith])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO x4 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO τ 2<;>linarith)])]);linarith;linarith;linarith;linarith]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO x4 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 1<;>linarith);(cases KO x5 2<;>[linarith;(cases KO ρ 0<;>linarith)])])]);linarith;linarith;linarith;linarith])])])])]
theorem OmH {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Ol7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV9 s dv info OA)
 linarith only[hL]
theorem Ol8 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:HZl H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ-393693:=by
 obtain ⟨⟨f6,f6_1⟩,f9,MX,_,Mv,Qf,_,_,⟨MQ,f19_1⟩,_,⟨RF,f22_1⟩,Vu,kG,_,ANa,_,_,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ+393692:=OC lY
 rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>linarith
theorem OmI {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-393693:=by
 have hL:=Ol8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LWA s dv info OA)
 linarith only[hL]
theorem Ol9 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:HZm H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,⟨MQ,f19_1⟩,Ko,VQ,Qb,Rm,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,Xc,WH,⟨ZC,f37_1⟩,Oy,⟨_,f111_1⟩,⟨AT7,f113_1⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g5,_⟩,⟨_,g6_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith;(cases KO x4 1<;>linarith)])]);linarith;(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>linarith)])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);linarith;linarith;linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO τ 1<;>[(cases KO x5 0<;>[linarith;(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(rcases VQ with VQ|VQ|VQ|⟨VQ,f24_1⟩<;>[linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);linarith])]);(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith;(cases KO x4 1<;>linarith)])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith])]);(cases KO x2 1<;>linarith);(cases KO x4 0<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO t 1<;>[linarith;(cases KO τ 1<;>linarith)]);linarith]);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 1<;>linarith);linarith;(cases KO x4 1<;>linarith)])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO t 1<;>[(cases KO x5 0<;>linarith);(cases KO x1 1<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);(cases KO x3 0<;>[(cases KO x5 1<;>[linarith;(cases KO ρ (-1)<;>[(cases KO a 6<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO x5 2<;>linarith)])]);linarith])]);linarith])])]);linarith;(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO x4 1<;>[(cases KO x5 0<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x3 0<;>[(cases KO x4 2<;>linarith);linarith])])])]);linarith;(cases KO x5 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])])]
theorem OmJ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+0:=by
 have hL:=Ol9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LWB s dv info OA)
 linarith only[hL]
theorem OyM {j:ℕ} (OA:j=1):
 Brp ⟨384313,925496,0,384310,-1125489,0,1850978⟩ Cp9 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=OmF s div info OA
  norm_num [Cp9,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmG s div info OA
  norm_num [Cp9,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmH s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cp9,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=OmI s div info OA
  norm_num [Cp9,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmJ s div info OA
  norm_num [Cp9,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OyO {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cp9.total
  ((⟨384313,925496,0,384310,-1125489,0,1850978⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cp9
   4199996 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cp9,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def CqA:SK:=⟨5530656,1514610,7480163,100359,107903,38338,426875⟩
theorem OmA (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:HZi H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+5530656:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,Uw,⟨_,f26_1⟩,Vu,Z9,tH,⟨AT7,f113_1⟩,AZL,⟨_,g1_1⟩,⟨g6,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-5530657:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x2 0<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO x3 1<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x2 1<;>linarith)])])])])]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith);linarith;linarith;linarith;linarith;(rcases AZL with AZL|AZL|AZL|AZL<;>linarith)]);(rcases tH with tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH|tH<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>linarith);(cases KO x1 1<;>linarith);linarith;linarith;linarith;linarith])])]
theorem OmK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(SB 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5530656:=by
 have hL:=OmA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV7 s dv info OA)
 linarith only[hL]
theorem OmB (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:HZj H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+1514610:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,Uw,VQ,PA,Vu,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,Sc,⟨ALO,_⟩,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_⟩:=hh
 by_contra! lY
 have KG:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1514611:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x5 0<;>[linarith;(cases KO ρ (-1)<;>[(rcases VQ with VQ|VQ<;>[(cases KO x1 2<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(rcases Vu with Vu|Vu|Vu|Vu|Vu|Vu|Vu<;>[(cases KO x3 (-1)<;>[(cases KO a 8<;>[linarith;(cases KO x1 4<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])])])]);(cases KO x0 1<;>[(cases KO H 0<;>[linarith;(cases KO a 5<;>linarith)]);linarith])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-4)<;>[(cases KO x3 (-2)<;>[(cases KO x5 3<;>linarith);linarith]);(cases KO x1 5<;>[(cases KO x4 3<;>linarith);(cases KO t 5<;>linarith)])])])])]);(cases KO x1 3<;>[(cases KO x4 2<;>linarith);(cases KO t 3<;>[linarith;(cases KO ρ (-2)<;>linarith)])]);linarith])])])]);linarith]);(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 1<;>linarith)])]);linarith])])]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>[linarith;(cases KO x2 1<;>linarith)]);(cases KO τ 2<;>[(cases KO x2 1<;>linarith);linarith])]);(cases KO x5 1<;>[linarith;(cases KO xC 1<;>[(cases KO H 1<;>[(cases KO x1 2<;>[linarith;(cases KO t 3<;>linarith)]);linarith]);(cases KO τ 3<;>[(cases KO H 1<;>[(cases KO x1 2<;>linarith);linarith]);(cases KO x2 2<;>linarith)])])])]);(cases KO x2 1<;>linarith);linarith]);(cases KO x2 1<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO x3 1<;>[(cases KO ρ 1<;>linarith);linarith])])]);linarith;(rcases Om with Om|Om|Om|Om<;>linarith);linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x4 1<;>[(cases KO t 2<;>[(cases KO x1 1<;>[(cases KO t 1<;>linarith);(cases KO τ 2<;>linarith)]);(cases KO x5 1<;>[linarith;(cases KO H 0<;>linarith)])]);linarith]);(cases KO x2 1<;>linarith);linarith])]);(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x3 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO ρ (-1)<;>linarith)])]);linarith])])])])]);(cases KO x2 1<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO φ 2<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>[(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>linarith);(cases KO H 2<;>linarith)])])]);linarith])]);(cases KO x4 (-1)<;>[(cases KO x2 2<;>linarith);(cases KO t 1<;>[linarith;(cases KO H 0<;>[linarith;(cases KO a 2<;>[(cases KO ρ 1<;>linarith);linarith])])])])])])]);(cases KO x2 1<;>linarith);linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>[linarith;(cases KO x5 0<;>[linarith;(cases KO φ 3<;>[(cases KO t 1<;>[linarith;(cases KO H 0<;>[(cases KO x1 1<;>[linarith;(cases KO x4 0<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x5 1<;>linarith)])])])]);(cases KO a 2<;>[(cases KO ρ 1<;>linarith);(cases KO x1 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x5 1<;>[linarith;(cases KO ρ 0<;>[(cases KO x3 0<;>[(cases KO t 4<;>[linarith;(cases KO x5 2<;>[linarith;(cases KO x1 2<;>linarith)])]);linarith]);linarith])])])])])])]);(cases KO x4 (-1)<;>linarith)])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>[linarith;(cases KO ρ 1<;>[(cases KO x5 1<;>[linarith;(cases KO φ 1<;>[(cases KO t 3<;>linarith);linarith])]);linarith])]);(cases KO x2 1<;>linarith);linarith;linarith;linarith])])]
theorem OmL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(SB 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+1514610:=by
 have hL:=OmB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV8 s dv info OA)
 linarith only[hL]
theorem OmC (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:HZk H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0-38338*xA+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,_⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,_,⟨Xc,f35_1⟩,⟨WH,f36_1⟩,ZC,kG,⟨tH,f39_1⟩,⟨qG,f42_1⟩,ZE,Sp,⟨ALO,_⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0+38338*xA-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=OC lY
 rcases Om with Om|Om|Om|Om<;>[(rcases RF with RF|RF<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x4 0<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)]);(cases KO t 1<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x4 1<;>linarith)])])])]);linarith])])])]);(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)]);linarith]);linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith]);linarith]);linarith;linarith;linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith]);(cases KO x2 1<;>linarith)]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 0<;>[(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 1<;>linarith);(cases KO x5 0<;>[(cases KO x3 (-1)<;>linarith);(cases KO x4 1<;>linarith)])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith])]);(cases KO x4 1<;>[linarith;(cases KO x6 1<;>[linarith;(cases KO ρ 1<;>linarith)])])]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>linarith);linarith]);linarith]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>linarith)]);(rcases RF with RF|RF<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x4 0<;>linarith);linarith]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 1<;>[linarith;(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x4 1<;>linarith)])])])])]);linarith])])]);(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x4 0<;>linarith);linarith]);(rcases RF with RF|RF<;>[linarith;(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 1<;>[linarith;(cases KO t 2<;>linarith)])])]);linarith])])])]
theorem OmM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(SB 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=OmC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LV9 s dv info OA)
 linarith only[hL]
theorem OmD (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:HZl H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ-7480163:=by
 obtain ⟨⟨f6,f6_1⟩,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,⟨RF,f22_1⟩,Vu,kG,⟨_,f111_1⟩,ANa,⟨AT7,f113_1⟩,ADO,⟨gC,_⟩,⟨g1,_⟩,⟨g4,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ+7480162:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO t 1<;>[linarith;(cases KO ρ 1<;>linarith)]);(rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith]);(cases KO x1 1<;>[linarith;(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);linarith;(cases KO φ 4<;>[(cases KO x2 (-1)<;>[(cases KO t 2<;>linarith);linarith]);(cases KO xC 5<;>linarith)])])]);linarith])]);linarith;(cases KO x1 1<;>linarith);linarith;(cases KO x1 1<;>[linarith;(cases KO x2 0<;>[(cases KO ρ 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>linarith)]);linarith])])])]
theorem OmN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(SB 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have hL:=OmD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LWA s dv info OA)
 linarith only[hL]
theorem OmE (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:HZm H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,_,⟨ZO,f12_1⟩,Mv,Qf,Rc,⟨MQ,f19_1⟩,Ko,_,Qb,Rm,⟨XJ,f33_1⟩,⟨Zc,f34_1⟩,Xc,WH,⟨ZC,f37_1⟩,Oy,⟨ALO,f111_1⟩,⟨_,f113_1⟩,⟨gC,_⟩,_,⟨_,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>linarith);linarith;(cases KO x4 1<;>linarith)])]);linarith;(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(rcases Ko with Ko|Ko<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO x0 1<;>linarith)])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);linarith;linarith;linarith;(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>linarith);(cases KO τ 1<;>[(cases KO ρ 0<;>linarith);(cases KO x1 1<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x1 1<;>linarith)]);(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(rcases Ko with Ko|Ko<;>[(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>linarith);linarith;(cases KO x4 1<;>linarith)])]);(cases KO x5 0<;>[linarith;(cases KO x4 0<;>[(cases KO x6 (-1)<;>[linarith;(cases KO ρ 1<;>linarith)]);(rcases Qb with Qb|Qb|Qb<;>[(cases KO t 1<;>[linarith;(cases KO ρ 0<;>linarith)]);linarith;linarith])])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(cases KO ρ 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>[(rcases Ko with Ko|Ko<;>linarith);linarith]);linarith])])]);linarith;(cases KO τ 1<;>[(cases KO x4 1<;>linarith);linarith])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>linarith);(cases KO ρ 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>linarith);(cases KO ρ 0<;>[linarith;(cases KO x6 0<;>[linarith;(cases KO x0 1<;>[(cases KO a 1<;>linarith);linarith])])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);(cases KO τ 1<;>linarith)])])]);(cases KO x4 1<;>linarith)]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);(cases KO x3 0<;>[(cases KO y 1<;>[(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x5 1<;>linarith)])]);(cases KO x5 1<;>[linarith;(cases KO x3 (-1)<;>[linarith;(cases KO x6 4<;>[(cases KO ρ (-1)<;>linarith);linarith])])])]);linarith])]);(cases KO x1 1<;>[(cases KO t 1<;>linarith);(cases KO x3 0<;>[(cases KO t 2<;>[linarith;(cases KO x1 2<;>[linarith;(cases KO x5 1<;>linarith)])]);linarith])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])]);(cases KO x5 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO ρ 0<;>[linarith;(cases KO x4 1<;>linarith)]);linarith]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 1<;>linarith);linarith])])])]
theorem OmO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(SB 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=OmE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LWB s dv info OA)
 linarith only[hL]
theorem OyN {j:ℕ} (OA:j=1):
 Brp ⟨357571,1139432,0,331725,-1339428,206743,1514604⟩ CqA 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=OmK s div info OA
  norm_num [CqA,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmL s div info OA
  norm_num [CqA,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmM s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [CqA,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=OmN s div info OA
  norm_num [CqA,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=OmO s div info OA
  norm_num [CqA,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem OyP {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:CqA.total
  ((⟨357571,1139432,0,331725,-1339428,206743,1514604⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs CqA
   4199998 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[CqA,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
