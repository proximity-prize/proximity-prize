import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OB" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def GUH (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<=a-2*x3+y+ρ-2*τ+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
  ((0<=a-2*x5/\0<=-a+2*x5+1))
theorem Id2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUH H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ASJ:=info.floor.first OA
 unfold zz at ASJ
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
 have MQ: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=OC OJ
 have Xt:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have Vu:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=OC ASJ
 have Z9:0<=φ+1:=OC ASJ
 have ZC:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have f40:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have ADO: 0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6: 0<=7-τ\/0<=τ-9\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g3:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUH
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC MQ
 .exact OC Ko
 .exact OC RF
 .exact OC Uw
 .exact OC Xt
 .exact OC Vu
 .exact OC Z9
 .exact OC ZC
 .exact OC f40
 .exact OC ALO
 .exact OC ANa
 .exact OC ADO
 .exact OC AX6
 .exact OC g1
 .exact OC g3
 .exact OC g6
def GUI (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=a-2*x4+y+ρ-2*τ+φ))/\
  ((0<=φ+1))/\
  ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<=t+x6-2*x7/\0<=-t-x6+2*x7+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x8-xC/\0<=-4*x8+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<=t+x6-2*x7/\0<=-t-x6+2*x7+1))/\
  ((0<=-4*x8+τ/\0<=4*x8-τ+3))
theorem Id3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUI H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have ASJ:=info.floor.first OA
 unfold zz at ASJ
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
 have OO:0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have MQ: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have Uw:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have VQ:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=OC OJ
 have PA: 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<=τ-1:=by clear * - d pos;omega
 have Vu:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=OC first
 have Rm:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have yQ:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have XJ:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=OC ASJ
 have Zc:0<=φ+1:=OC ASJ
 have Xc:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have kG:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have XW:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have f44:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.2
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sc:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have f46:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have AX6: 0<=7-τ\/0<=τ-9\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g7:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=OB
 have g8:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=OB
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold GUI
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Xc
 .exact OC kG
 .exact OC XW
 .exact OC f44
 .exact OC Sc
 .exact OC f46
 .exact OC ALO
 .exact OC AX6
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g3
 .exact OC g4
 .exact OC g6
 .exact OC g7
 .exact OC g8
 .exact OC g9
def GUJ (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<=a-2*x3+y+ρ-2*τ+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem Id4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUJ H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have ASJ:=info.floor.first OA
 unfold zz at ASJ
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
 have MQ: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have RF:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have PA:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Vu:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Xc:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have ZC:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=OC ASJ
 have kG:0<=φ+1:=OC ASJ
 have Oy:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have Sp:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have f50:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ADO: 0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUJ
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Xc
 .exact OC ZC
 .exact OC kG
 .exact OC Oy
 .exact OC Sp
 .exact OC f50
 .exact OC ALO
 .exact OC ADO
 .exact OC g2
def GUK (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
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
  ((0<=a-2*x2+y+ρ-2*τ+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x2-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=a-2*x2+y+ρ-2*τ))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<=a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ+1))/\
  ((0<=a-2*x4/\0<=-a+2*x4+1))
theorem Id5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUK H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have ASJ:=info.floor.first OA
 unfold zz at ASJ
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have Ko: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\0<=-(a-1):=OC sim
 have PA:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=OC ASJ
 have Vu:0<=φ+1:=OC ASJ
 have WH:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have kG:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have COf:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have ADO: 0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g3:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUK
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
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
 .exact OC PA
 .exact OC Vu
 .exact OC WH
 .exact OC kG
 .exact OC ALO
 .exact OC ANa
 .exact OC COf
 .exact OC ADO
 .exact OC g1
 .exact OC g3
 .exact OC g5
def GUL (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=a-2*x4+y+ρ-2*τ+φ))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x5-xC/\0<=-4*x5+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=-4*x5+τ/\0<=4*x5-τ+3))
theorem Id6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUL H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ASJ:=info.floor.first OA
 unfold zz at ASJ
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
 have MQ: 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have Ko:0<=-τ\/0<=-y:=OC yu
 have Qb: 0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have BZX:=s.ht;clear * - d e0 BZX;omega
 have Rm:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have XJ:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have Xc:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=OC ASJ
 have WH:0<=φ+1:=OC ASJ
 have Sc:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).AE6.1
   simp only[zz,AIO] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ZE:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ALO: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ADO: 0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have AX6: 0<=7-τ\/0<=τ-9\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g6:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold GUL
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Qb
 .exact OC Rm
 .exact OC XJ
 .exact OC Xc
 .exact OC WH
 .exact OC Sc
 .exact OC ZE
 .exact OC ALO
 .exact OC ADO
 .exact OC AX6
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g6
def Cpw:SK:=⟨5516103,2257692,393693,100359,107903,38338,426875⟩
theorem Obb (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUH H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ+5516103:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,Uw,⟨Xt,f25_1⟩,Vu,Z9,ZC,f40,⟨_,f111_1⟩,_,ADO,AX6,⟨g1,_⟩,_,⟨g6,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-5516104:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x2 0<;>[(cases KO x3 0<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO a 3<;>[(cases KO x5 1<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x2 (-1)<;>[linarith;(cases KO ρ (-1)<;>linarith)])])])]);linarith]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>linarith)]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 (-1)<;>[(cases KO ρ 1<;>linarith);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO t 1<;>[linarith;(cases KO H 0<;>[linarith;(cases KO a 2<;>linarith)])])])]);(cases KO x3 (-1)<;>[(cases KO ρ 1<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[linarith;(cases KO x1 3<;>[linarith;(cases KO x3 (-4)<;>[(cases KO xC 5<;>[linarith;(cases KO x1 4<;>[linarith;(rcases AX6 with AX6|AX6|AX6<;>[linarith;(cases KO x1 5<;>linarith);linarith])])]);linarith])]);linarith])]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO t 1<;>[linarith;(cases KO φ 1<;>[linarith;(cases KO H 0<;>[linarith;(cases KO a 2<;>linarith)])])])])])])])])]
theorem Obw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(SB 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5516103:=by
 have hL:=Obb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id2 s dv info OA)
 linarith only[hL]
theorem Obc (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:GUI H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ+2257692:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,Uw,VQ,PA,Vu,⟨Rm,f31_1⟩,⟨yQ,f32_1⟩,XJ,Zc,⟨Xc,f35_1⟩,⟨kG,f38_1⟩,XW,f44,Sc,f46,⟨ALO,_⟩,AX6,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,g4_1⟩,⟨_,g6_1⟩,⟨g7,_⟩,⟨g8,_⟩,⟨g9,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-2257693:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x3 0<;>[(cases KO a 2<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[(cases KO ρ (-1)<;>[linarith;(cases KO t 1<;>linarith)]);(rcases VQ with VQ|VQ<;>[(cases KO x7 2<;>[linarith;(cases KO x3 (-1)<;>[(rcases Vu with Vu|Vu|Vu|Vu|Vu|Vu|Vu<;>[(cases KO x4 2<;>[linarith;(cases KO a 9<;>[(cases KO x1 4<;>[linarith;(cases KO t 4<;>linarith)]);(cases KO x5 2<;>[linarith;(cases KO x7 4<;>[linarith;(cases KO x3 (-2)<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])])])])])]);linarith;linarith;linarith;(cases KO x1 4<;>[linarith;(cases KO t 4<;>[linarith;(cases KO x7 4<;>[linarith;(cases KO x3 (-2)<;>[linarith;(cases KO ρ (-3)<;>[(cases KO x1 5<;>linarith);linarith])])])])]);linarith;linarith]);(cases KO x1 2<;>[linarith;(cases KO x4 1<;>[linarith;(cases KO x0 1<;>[(cases KO H 0<;>[linarith;(cases KO a 5<;>[(cases KO ρ (-1)<;>linarith);linarith])]);linarith])])])])]);linarith])])])]);linarith]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x5 1<;>[(cases KO x1 1<;>linarith);linarith])]);(cases KO x2 1<;>linarith);linarith;linarith;linarith;(cases KO x4 0<;>[linarith;(cases KO x5 1<;>[(cases KO x1 1<;>linarith);linarith])]);(cases KO x4 0<;>[linarith;(cases KO x5 1<;>[(cases KO x1 1<;>linarith);linarith])])]);linarith;linarith]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x6 0<;>[linarith;(cases KO x5 1<;>[(cases KO x7 1<;>[(cases KO x4 0<;>[linarith;(cases KO x1 1<;>linarith)]);linarith]);(rcases OO with OO|OO|OO<;>[(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith);linarith;linarith]);(rcases Om with Om|Om|Om|Om<;>linarith);linarith])])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x7 1<;>[linarith;(cases KO x6 1<;>linarith)]);linarith;linarith]);(cases KO x4 0<;>[(cases KO x3 1<;>[(cases KO x0 1<;>[(cases KO a 1<;>[(cases KO x7 0<;>[(cases KO ρ 1<;>linarith);linarith]);(cases KO x1 1<;>[linarith;(cases KO x5 1<;>[(cases KO x6 0<;>linarith);linarith])])]);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)])])]);linarith]);(rcases Om with Om|Om|Om|Om<;>[linarith;(cases KO x7 1<;>[linarith;(cases KO x5 1<;>linarith)]);linarith;linarith])]);(cases KO x3 1<;>[(cases KO ρ 1<;>[(cases KO x5 1<;>[(cases KO x1 1<;>[linarith;(cases KO x7 1<;>linarith)]);(rcases Om with Om|Om|Om|Om<;>linarith)]);(cases KO x4 (-1)<;>[(rcases OO with OO|OO|OO<;>linarith);linarith])]);(cases KO x2 3<;>[linarith;(cases KO ρ 3<;>linarith)])])])])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith)]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x4 0<;>[(cases KO x6 0<;>[linarith;(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])])]);(cases KO x2 1<;>linarith)]);(cases KO x4 0<;>[(cases KO x6 0<;>[linarith;(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])])]);(cases KO x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO φ 2<;>[(cases KO x0 1<;>[(cases KO τ 2<;>[(cases KO x2 1<;>linarith);(cases KO x1 1<;>[linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x4 0<;>linarith);linarith;linarith;linarith;linarith;(cases KO x4 0<;>linarith);(cases KO x4 0<;>[(cases KO x7 1<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)])]);linarith])])])]);(cases KO x6 0<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>linarith)]);(cases KO x2 1<;>linarith)])])]);(cases KO x4 (-1)<;>[(cases KO x2 2<;>[linarith;(rcases OO with OO|OO|OO<;>linarith)]);(cases KO x0 1<;>[(cases KO ρ 1<;>[(cases KO x5 1<;>[(cases KO x1 1<;>linarith);(cases KO x7 1<;>[linarith;(cases KO xC 1<;>[(cases KO ρ 0<;>linarith);linarith])])]);linarith]);(cases KO x6 0<;>[linarith;(cases KO t 2<;>[(cases KO x4 0<;>linarith);(cases KO xC 1<;>[(cases KO x1 1<;>linarith);linarith])])])])])]);(cases KO ρ 1<;>[(cases KO x6 0<;>[linarith;(cases KO x4 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])]);(cases KO x2 1<;>linarith)])]);(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);(cases KO x2 3<;>[linarith;(cases KO φ 4<;>[linarith;(cases KO x2 4<;>[(cases KO x4 (-4)<;>[linarith;(cases KO t 1<;>[linarith;(cases KO x5 1<;>[(cases KO x6 (-3)<;>linarith);(cases KO x1 1<;>linarith)])])]);(rcases AX6 with AX6|AX6|AX6<;>[linarith;(cases KO x2 5<;>[linarith;(cases KO x6 (-7)<;>[(cases KO x7 (-4)<;>[(cases KO x8 3<;>[linarith;(cases KO x3 3<;>[(cases KO x4 (-10)<;>linarith);linarith])]);(cases KO xC 9<;>[linarith;(cases KO x2 6<;>[linarith;(cases KO x8 3<;>linarith)])])]);(cases KO x4 (-7)<;>linarith)])]);(cases KO x7 (-3)<;>[linarith;(cases KO x3 2<;>[(cases KO x0 1<;>[(cases KO ρ 3<;>linarith);linarith]);linarith])])])])])]);(cases KO x3 1<;>[(cases KO x4 (-2)<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO x8 2<;>[linarith;(cases KO x7 (-3)<;>[linarith;(cases KO x0 1<;>[(cases KO ρ 3<;>linarith);linarith])])])])])])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 1<;>linarith);(cases KO x2 1<;>linarith)]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x5 1<;>[(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);linarith]);linarith]);(cases KO x5 1<;>[(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);(rcases OO with OO|OO|OO<;>[linarith;(cases KO x2 3<;>[linarith;(cases KO x4 (-4)<;>linarith)]);linarith])]);linarith])])])])])]
theorem Obx {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(SB 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+2257692:=by
 have hL:=Obc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id3 s dv info OA)
 linarith only[hL]
theorem Obd (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:GUJ H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ):
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0-38338*xA+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,MX,_,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨Xc,f35_1⟩,ZC,kG,Oy,_,f50,⟨_,f111_1⟩,ADO,⟨_,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0+38338*xA-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 0<;>linarith);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>linarith)])])])]);(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO ρ 1<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO t 1<;>[linarith;(cases KO φ 1<;>[(cases KO x3 0<;>linarith);(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>linarith);(cases KO ρ 1<;>linarith)])])])])]);(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>linarith)])]);linarith;linarith])]
theorem Oby {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(SB 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Obd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id4 s dv info OA)
 linarith only[hL]
theorem Obe (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:GUK H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,MX,_,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,_,⟨RF,f22_1⟩,_,Vu,_,kG,_,ANa,_,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ+393692:=OC lY
 rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>linarith
theorem Obz {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(SB 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))-393693:=by
 have hL:=Obe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id5 s dv info OA)
 linarith only[hL]
theorem Obf (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUL H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Qb,Rm,⟨XJ,f33_1⟩,Xc,WH,Sc,ZE,⟨ALO,_⟩,_,AX6,⟨gdv,_⟩,_,_,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO x4 0<;>linarith);linarith;(cases KO x4 0<;>linarith);linarith;linarith;linarith;(cases KO x4 0<;>linarith);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;(cases KO τ 1<;>linarith);linarith;linarith;linarith;linarith;(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>linarith);(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);(rcases Ko with Ko|Ko<;>linarith)])]);linarith]);(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])]);(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);(rcases Ko with Ko|Ko<;>linarith)])]);(cases KO x2 3<;>[linarith;(cases KO ρ 3<;>[linarith;(rcases AX6 with AX6|AX6|AX6<;>[linarith;(cases KO x2 5<;>linarith);linarith])])])])])]);(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 0<;>[(cases KO y 1<;>[linarith;(cases KO ρ (-1)<;>[linarith;(cases KO x0 1<;>[(cases KO a 3<;>linarith);linarith])])]);linarith])])]);(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x3 0<;>linarith)])])]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x4 0<;>linarith)])]);(cases KO x4 0<;>[linarith;(rcases Qb with Qb|Qb|Qb<;>[(rcases Ko with Ko|Ko<;>[(cases KO y 1<;>[linarith;(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO t 2<;>linarith)])]);linarith]);linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);linarith])])])]
theorem Ob0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(SB 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=Obf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id6 s dv info OA)
 linarith only[hL]
theorem Olt {j:ℕ} (OA:j=0):
 Brp ⟨353933,1168536,0,232186,-1368533,973956,841956⟩ Cpw 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Obw s div info OA
  norm_num [Cpw,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Obx s div info OA
  norm_num [Cpw,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Oby s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cpw,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Obz s div info OA
  norm_num [Cpw,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob0 s div info OA
  norm_num [Cpw,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Olx {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cpw.total
  ((⟨353933,1168536,0,232186,-1368533,973956,841956⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cpw
   4199999 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cpw,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
def Cpx:SK:=⟨5189310,5727531,393693,100359,107903,38338,426875⟩
theorem Obg (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUH H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ+5189310:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,RF,Uw,⟨Xt,f25_1⟩,Vu,Z9,ZC,f40,⟨_,f111_1⟩,ANa,ADO,AX6,⟨g1,g1_1⟩,⟨g3,g3_1⟩,⟨g6,g6_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-5189311:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(cases KO x2 0<;>[(cases KO x3 0<;>[linarith;(rcases RF with RF|RF<;>[linarith;(cases KO a 3<;>[(cases KO x5 1<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x2 (-1)<;>[linarith;(cases KO ρ (-1)<;>[(cases KO x3 1<;>linarith);linarith])])])])]);linarith]);(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[linarith;(cases KO x2 0<;>[(cases KO a 6<;>[(cases KO t 3<;>linarith);(cases KO x5 3<;>[linarith;(cases KO xC 1<;>[(cases KO x3 1<;>linarith);(cases KO x1 2<;>linarith)])])]);linarith])]);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>linarith);(cases KO x2 1<;>[(cases KO ρ 1<;>[(cases KO x3 0<;>linarith);(cases KO x3 (-1)<;>linarith)]);linarith])])]);(rcases ZC with ZC|ZC|ZC|ZC|ZC|ZC|ZC|ZC<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>[linarith;(cases KO x3 0<;>[linarith;(cases KO a 4<;>[linarith;(cases KO x5 2<;>linarith)])])]);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>linarith)]);(cases KO x3 (-1)<;>[(cases KO ρ 1<;>linarith);(cases KO t 1<;>[(cases KO τ 2<;>[(cases KO x1 1<;>linarith);linarith]);(cases KO x5 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 0<;>[(cases KO xC 1<;>[linarith;(cases KO x1 2<;>linarith)]);(cases KO t 2<;>[(cases KO ρ 0<;>linarith);linarith])])])])]);(cases KO x3 (-1)<;>[(cases KO ρ 1<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[(cases KO x1 2<;>linarith);(cases KO x1 3<;>[linarith;(cases KO x3 (-4)<;>[(cases KO xC 5<;>[linarith;(cases KO x1 4<;>[linarith;(rcases AX6 with AX6|AX6|AX6<;>[linarith;(cases KO x1 5<;>[linarith;(cases KO ρ 4<;>linarith)]);linarith])])]);(cases KO a 2<;>linarith)])]);linarith])]);(cases KO τ 2<;>[(cases KO x1 1<;>linarith);(cases KO t 1<;>[linarith;(cases KO x5 1<;>[(cases KO φ 1<;>linarith);(cases KO x3 0<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x1 2<;>linarith)])]);(cases KO a 4<;>linarith)])])])])])])])])]
theorem Ob1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(SB 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5189310:=by
 have hL:=Obg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id2 s dv info OA)
 linarith only[hL]
theorem Obh (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:GUI H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ):
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ+5727531:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,MX,⟨Pt,f11_1⟩,_,Mv,Qf,Rc,TZ,OO,⟨MQ,f19_1⟩,Ko,Om,Uw,_,PA,_,⟨Rm,_⟩,_,XJ,Zc,⟨Xc,_⟩,⟨kG,f38_1⟩,XW,f44,Sc,f46,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_,_,_⟩:=hh
 by_contra! lY
 have KG:0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-5727532:=OC lY
 rcases PA with PA|⟨PA,f26_1⟩<;>[(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases Uw with Uw|Uw|Uw<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>linarith);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Om with Om|Om|Om|Om<;>linarith);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])]);(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>linarith);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x1 1<;>[linarith;(cases KO x4 0<;>linarith)]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO φ 2<;>[(cases KO t 1<;>[(cases KO x7 0<;>[(cases KO τ 2<;>linarith);linarith]);(cases KO x1 1<;>[linarith;(cases KO x4 0<;>linarith)])]);(cases KO x4 (-1)<;>linarith)]);(cases KO ρ 1<;>[(cases KO x6 0<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO x4 0<;>linarith)])]);(rcases OO with OO|OO|OO<;>[(cases KO x2 2<;>linarith);(cases KO x2 3<;>[linarith;(cases KO φ 4<;>linarith)]);linarith])])])])])])]);(rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[linarith;(rcases XW with XW|XW|XW|XW|XW|XW|XW|XW<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])])])]
theorem Ob2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(SB 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5727531:=by
 have hL:=Obh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id3 s dv info OA)
 linarith only[hL]
theorem Obi (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:GUJ H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ):
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0-38338*xA+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,MX,⟨Pt,f11_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Om,RF,PA,Vu,⟨Xc,f35_1⟩,ZC,kG,Oy,Sp,f50,⟨_,f111_1⟩,ADO,⟨_,g2_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0+38338*xA-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-1:=OC lY
 rcases Ko with ⟨Ko,f20_1⟩|⟨Ko,f20_1⟩<;>[(rcases RF with RF|RF<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(cases KO x3 0<;>linarith);(cases KO t 1<;>[linarith;(cases KO x1 1<;>[linarith;(cases KO ρ 0<;>[(cases KO x3 1<;>linarith);linarith])])])])]);(rcases Om with Om|Om|Om|Om<;>[linarith;(rcases PA with ⟨PA,f26_1⟩|⟨PA,f26_1,f26_2⟩<;>[(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO t 1<;>[linarith;(cases KO ρ 1<;>[linarith;(cases KO x3 (-1)<;>linarith)])]);(cases KO t 1<;>[linarith;(cases KO φ 1<;>[(cases KO x3 0<;>linarith);(cases KO x3 (-1)<;>[(rcases ADO with ADO|ADO|ADO<;>[linarith;(cases KO x2 3<;>linarith);linarith]);(cases KO ρ 1<;>linarith)])])])])]);(rcases Oy with Oy|Oy|Oy|Oy|Oy|Oy|Oy|Oy<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases Sp with Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp|Sp<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x3 0<;>[linarith;(cases KO ρ 1<;>linarith)]);(cases KO x3 0<;>[linarith;(cases KO ρ 1<;>linarith)]);linarith;linarith;linarith;(cases KO x3 0<;>[linarith;(cases KO ρ 1<;>linarith)]);(cases KO x3 0<;>[linarith;(cases KO ρ 1<;>linarith)])]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases KO ρ 1<;>linarith);(cases KO x3 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO ρ 1<;>linarith)]);(cases KO x3 0<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>[linarith;(cases KO x2 3<;>[linarith;(cases KO ρ 3<;>linarith)]);linarith])])]);(cases KO ρ 1<;>linarith)])])])]);linarith;linarith])]
theorem Ob3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(SB 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have hL:=Obi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id4 s dv info OA)
 linarith only[hL]
theorem Obk (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:GUK H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ):
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,MX,_,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,_,⟨RF,f22_1⟩,PA,Vu,WH,kG,_,ANa,COf,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ+393692:=OC lY
 rcases kG with kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG|kG<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases WH with WH|WH|WH|WH|WH|WH|WH|WH<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases KO x2 0<;>linarith)])]
theorem Ob4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(SB 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))-393693:=by
 have hL:=Obk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id5 s dv info OA)
 linarith only[hL]
theorem Obl (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:GUL H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ):
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,MX,⟨Pt,f11_1⟩,⟨ZO,f12_1⟩,Mv,Qf,Rc,TZ,⟨MQ,f19_1⟩,Ko,Qb,Rm,⟨XJ,f33_1⟩,Xc,WH,Sc,ZE,⟨ALO,_⟩,ADO,AX6,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g6,_⟩⟩:=hh
 by_contra! lY
 have KG:0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-1:=OC lY
 rcases Rm with Rm|Rm|Rm<;>[(rcases Sc with Sc|Sc|Sc|Sc|Sc|Sc|Sc|Sc<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);linarith;(cases KO x4 0<;>[linarith;(rcases Ko with Ko|Ko<;>[(cases KO t 1<;>linarith);(cases KO x0 1<;>linarith)])]);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])]);(rcases ZE with ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE|ZE<;>[linarith;linarith;(cases KO τ 1<;>linarith);linarith;linarith;linarith;(rcases Ko with Ko|Ko<;>[linarith;(cases KO t 1<;>linarith)]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO x2 2<;>linarith)]);(cases KO t 1<;>[(cases KO ρ 1<;>linarith);(cases KO x1 1<;>[(cases KO x3 0<;>[linarith;(cases KO τ 2<;>[(cases KO x2 1<;>linarith);linarith])]);(cases KO ρ 1<;>[(cases KO x4 0<;>linarith);linarith])])])]);linarith])]);(cases KO x3 1<;>[(cases KO x4 (-1)<;>[(cases KO xC 1<;>[linarith;(cases KO τ 3<;>[linarith;(cases KO x2 2<;>linarith)])]);(rcases Ko with Ko|Ko<;>[linarith;(cases KO ρ 1<;>[(cases KO x2 1<;>linarith);(cases KO τ 2<;>[linarith;(cases KO t 1<;>linarith)])])])]);(cases KO x2 3<;>[(rcases Ko with Ko|Ko<;>[linarith;(rcases ADO with ADO|ADO|ADO<;>linarith)]);(cases KO ρ 3<;>[linarith;(rcases AX6 with AX6|AX6|AX6<;>[(rcases Ko with Ko|Ko<;>[linarith;(cases KO x2 4<;>linarith)]);(cases KO x2 5<;>linarith);linarith])])])])])]);(rcases Ko with Ko|Ko<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO t 1<;>[(cases KO x4 0<;>linarith);(cases KO x1 1<;>[(cases KO ρ 0<;>linarith);(cases KO x3 0<;>[(cases KO y 1<;>[(cases KO x4 1<;>linarith);(cases KO ρ (-1)<;>[(cases KO x4 2<;>[linarith;(cases KO a 7<;>[(cases KO x1 3<;>linarith);linarith])]);(cases KO x0 1<;>[(cases KO a 3<;>linarith);linarith])])]);linarith])])]);linarith;(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])]);(cases KO x4 0<;>[linarith;(cases KO a 2<;>[(cases KO t 1<;>linarith);(cases KO x1 1<;>[linarith;(cases KO x3 0<;>[(cases KO x4 1<;>linarith);linarith])])])])]);(rcases Ko with Ko|Ko<;>[(rcases Qb with Qb|Qb|Qb<;>[(cases KO y 1<;>[(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO x1 1<;>[(cases KO ρ 0<;>[linarith;(cases KO t 1<;>linarith)]);(cases KO t 2<;>linarith)])]);linarith;(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])]);(cases KO x4 0<;>[linarith;(cases KO t 1<;>linarith)])])]
theorem Ob5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(SB 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=Obl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Id6 s dv info OA)
 linarith only[hL]
theorem Olu {j:ℕ} (OA:j=0):
 Brp ⟨272235,1822120,0,72309,-2022122,1599381,1060883⟩ Cpx 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have Kw:=s.kind
 interval_cases k
 .have v:=Ob1 s div info OA
  norm_num [Cpx,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob2 s div info OA
  norm_num [Cpx,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob3 s div info OA
  by_cases ap:(1:ℤ)<=a<;>norm_num [Cpx,SK.pen,SK.node,lK.eval,ap] at v ⊢<;>linarith only[v]
 .have v:=Ob4 s div info OA
  norm_num [Cpx,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
 .have v:=Ob5 s div info OA
  norm_num [Cpx,SK.pen,SK.node,lK.eval] at v ⊢
  linarith only[v]
theorem Oly {W A R H Ws S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Ws S U C B) (uc:4*U<=W+n0+n1)
 (RA:Cpx.total
  ((⟨272235,1822120,0,72309,-2022122,1599381,1060883⟩:lK).eval
   (8*A+20*R-8*(262144+U)) H A Ws (262144+U) C B) n0 n1 v den E i m):
  ABs Cpx
   4200001 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold ABs
 simp only[Cpx,SK.total,lK.eval] at RA ⊢
 norm_num
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,ha,RA,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.vA
