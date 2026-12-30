import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
local notation "OE" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OB" => (by clear * - ;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open Polynomial ubl ubY ubY.Mt u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 12500000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] LY
variable {D:Mt} {S:Ra D} {p q r:Fld[X]}
variable {data:A0x S p q r} {g:Fld}
def SB (h τ:ℤ):ℤ:=if τ%(2*h)=0/\ 0<=τ then τ else W5 h τ
theorem O5O {D:Mt} {S:Ra D} {p q r:Fld[X]}
  {data:A0x S p q r} (F:BJm data) (s:Finset L):
  8*(∑ x∈s,SB F.order (AlO data x))<=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have nz (p:Fld[X]) (pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have md:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=HC7 (F.d0.map jK) (F.e0.map jK)
   (nz _ F.Ic5) (nz _ F.GTY) (by rw[md];exact nz _ F.LEC) s
 rw[md,natDegree_map_eq_of_injective (jK).injective] at b
 have pos:(0:ℤ)<F.order:=by exact_mod_cast F.EqC
 have bound (x:L) (_:x∈s):
   SB F.order (AlO data x)<=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.IcO]
  generalize (F.d0.map jK).rootMultiplicity x=n
  unfold SB
  split_ifs with AE6
  .obtain ⟨c,hc⟩:=Int.dvd_of_emod_eq_zero AE6.1
   have K2:(n:ℤ)=2*c:=mul_left_cancel₀ pos.ne' (by linarith only[hc])
   have hm:(n:ℤ)%2=0:=by omega
   simp [hm]
  unfold W5
  split_ifs with e v
  . have en:(n:ℤ)=2:=mul_left_cancel₀ pos.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  . have en:(n:ℤ)=4:=by
      obtain ⟨AM1,GqC⟩:=v
      rw[AM1] at GqC
      omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg pos.le (by omega)) ?_
  rw[<-mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by omega) pos.le
 have a:=Finset.sum_le_sum bound
 rw[<-Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b pos.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.IZ8
 have ha:8*F.order=2^(F.j+3):=by unfold BJm.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.Px,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,<-Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have g':8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only [u,g']
def FLw (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (SB h τ) φ+r.node k+(r.i*i+r.m*m)
def Brp (p:lK) (r:SK) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
 EX9 a ρ τ ->AJC j a ρ τ y t φ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (SB h τ) φ+r.node k+(r.i*i+r.m*m)
def ABs (r:SK) (X7 XC W n0 n1 v den E i m:ℤ):Prop:=
  4*(X7*262144+10000000+r.den*den)<=
   (16000000+XC)*W+(4*r.z+XC)*n0+(4*r.o+XC)*n1-
   4*r.v*v+4*r.i*i+4*r.m*m-4*r.e*E
end ProximityPrize.SubmissionBinaryLower.ufn.vA
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
theorem KO (a b:ℤ):a<b\/b<=a:=lt_or_ge a b
def Flu (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x1/\0<=-x1+1))/\
  ((0<=a-x1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<=xC))/\
  ((0<=xC-τ+4))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-4*x4+τ/\0<=4*x4-τ))/\
  ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
  ((0<=t-2*x6/\0<=-t+2*x6))/\
  ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ))/\
  ((0<=a-x1-2*x9/\0<=-a+x1+2*x9))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a-2*x9/\0<=-a+2*x9+1))
theorem HUG {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (OA:3<=l/\l<=4):
  Flu H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (SB 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ⟩:=s.z rfl
 have f:=s.fl OA.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OE az sz rz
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
 have Rc:0<=(SB 4 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 4 τ)-τ+4:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=7-τ\/0<=τ-9\/0<=(SB 4 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=OC hp
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=OC OJ
 have VQ:0<=τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=OC dv
 have Xt:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC az
 have PA:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC sz
 have Vu:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=OC hrz
 have g2:(a%2)=a-2*(a/2):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g10:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Flu
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Om
 .exact OC VQ
 .exact OC Xt
 .exact OC PA
 .exact OC Vu
 .exact OC g2
 .exact OC g4
 .exact OC g10
def Flv (H a i m t x0 x1 KW LH x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x1+2*x2/\0<=a-x1-2*x2))/\
  ((0<=x1/\0<=-x1+1))/\
  ((0<=a-x1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x3+τ/\0<=2*x3-τ))/\
  ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
  ((0<=H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<=xC))/\
  ((0<=xC-τ+4))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=-a+1)\/(0<=-H)\/(0<=-τ+3)\/(0<=i-1))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
  ((0<=-4*x5+τ/\0<=4*x5-τ))/\
  ((0<=a-2*x6+y+ρ-2*τ/\0<=-a+2*x6-y-ρ+2*τ))/\
  ((0<=t-2*x7/\0<=-t+2*x7))/\
  ((0<=a+t-4*x8+y+ρ-2*τ/\0<=-a-t+4*x8-y-ρ+2*τ))/\
  ((0<=-a-t+2*x9-y-ρ+2*τ/\0<=a+t-2*x9+y+ρ-2*τ))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<=-τ+7)\/(0<=t+x9)\/(0<=t-4*KW+x9/\0<=-t+4*KW-x9))/\
  ((0<=τ-5)\/(0<=-τ+3)\/(0<=a-4)\/(0<=-a+2)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=H-5)\/(0<=-H+3)\/(0<=m-1))/\
  ((0<=xC))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=4*x5-τ/\0<=-4*x5+τ))/\
  ((0<=8*LH-xC/\0<=-8*LH+xC))/\
  ((0<=a-x1-2*x2/\0<=-a+x1+2*x2))/\
  ((0<=a-2*x2/\0<=-a+2*x2+1))/\
  ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
  ((0<=a-2*x6+y+ρ-2*τ/\0<=-a+2*x6-y-ρ+2*τ+1))/\
  ((0<=t-4*KW+x9/\0<=-t+4*KW-x9+3))
theorem HUH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (OA:3<=l/\l<=4):
  Flv H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) ((t+(a+y+ρ-2*τ+t)/2)/4) (τ/8) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ+t)/2) (SB 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have KX:=s.one rfl
 obtain ⟨d,OJ,pos,first,tr⟩:=s.o rfl
 have f:=s.fl OA.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OE az sz rz
 have UZ (h₀:τ=4) (ACX:a=3) (AM1:ρ=0) (BNz:H=4):1<=m:=s.UZ rfl h₀ ACX AM1 BNz OA.1 OA.2
 have AJO (h₀:8<=τ) (ACX:8*a+20*ρ-8*τ= -8) (AM1:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.AJO OA.2 h₀ (.inl ⟨rfl,ACX⟩)).odd OA.1 AM1
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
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
 have Rc:0<=(SB 4 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 4 τ)-τ+4:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=7-τ\/0<=τ-9\/0<=(SB 4 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=OC hp
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=OC OJ
 have VQ:0<=1-a\/0<=-H\/0<=3-τ\/0<=i-1:=OC KX
 have Xt:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=OD d pos
 have Qb:0<=τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=OC dv
 have Rm:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC az
 have yQ:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC sz
 have XJ:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=OC hrz
 have Zc:0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t/\0<=-(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t):=OC hrz
 have Xc:0<=(8*a+20*ρ-8*τ)+7\/0<=7-τ\/0<=t+((a+y+ρ-2*τ+t)/2)\/0<=t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2):=OD AJO d
 have WH:0<=τ-(5)\/0<=(3)-τ\/0<=a-(4)\/0<=(2)-a\/0<=ρ-(1)\/0<=(-1)-ρ\/0<=H-(5)\/0<=(3)-H\/0<=m-1:=OC UZ
 have SU : 0<=(SB 4 τ):=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have gdv:τ=4*(τ/4):=OC dv
 have gC : (SB 4 τ) = 8*(τ/8):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g2:(a%2)=a-2*(a/2):=OB
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g5:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g7:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g11:0<=(t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=3-((t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)):=OB
 unfold Flv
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
 .exact OC Om
 .exact OC VQ
 .exact OC Xt
 .exact OC Qb
 .exact OC Rm
 .exact OC yQ
 .exact OC XJ
 .exact OC Zc
 .exact OC Xc
 .exact OC WH
 .exact OC SU
 .exact OC ALO
 .exact OC gdv
 .exact OC gC
 .exact OC g2
 .exact OC g3
 .exact OC g5
 .exact OC g7
 .exact OC g11
def Flw (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ):Prop:=
  ((0<=x1/\0<=-x1+1))/\
  ((0<=a-x1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+4))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ))/\
  ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=-4*x4+τ/\0<=4*x4-τ))/\
  ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
  ((0<=t-2*x6/\0<=-t+2*x6))/\
  ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=4*x4-τ/\0<=-4*x4+τ))/\
  ((0<=a-x1-2*x9/\0<=-a+x1+2*x9))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=t-2*x6/\0<=-t+2*x6+1))/\
  ((0<=a-2*x9/\0<=-a+2*x9+1))
theorem HUI {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (OA:3<=l/\l<=4):
  Flw H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,OJ,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl OA.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OE az sz rz
 have hp:=s.umi
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=OC ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f7:0<=a:=OC ha
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have ZO:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ):=OC d
 have Rc:0<=(SB 4 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 4 τ)-τ+4:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=7-τ\/0<=τ-9\/0<=(SB 4 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Ko:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=OC hp
 have Om:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=OC OJ
 have Xt:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have PA:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have Zc:0<=τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=OC dv
 have Xc:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC az
 have WH:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC sz
 have ZC:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=OC hrz
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have ANa:0<=τ:=by exact s.ht
 have gdv:τ=4*(τ/4):=OC dv
 have g2:(a%2)=a-2*(a/2):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g10:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Flw
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Om
 .exact OC Xt
 .exact OC PA
 .exact OC Zc
 .exact OC Xc
 .exact OC WH
 .exact OC ZC
 .exact OC ALO
 .exact OC ANa
 .exact OC gdv
 .exact OC g2
 .exact OC g4
 .exact OC g7
 .exact OC g10
def Flx (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-x0/\0<=x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+4))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=-4*x3+τ/\0<=4*x3-τ))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=t-2*x5/\0<=-t+2*x5))/\
  ((0<=a+t-4*x6+y+ρ-2*τ/\0<=-a-t+4*x6-y-ρ+2*τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=8*x7-xC/\0<=-8*x7+xC))/\
  ((0<=a+t-x0-4*x6+y+ρ-2*τ/\0<=-a-t+x0+4*x6-y-ρ+2*τ))/\
  ((0<=a-x1-2*x8/\0<=-a+x1+2*x8))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=a-2*x8/\0<=-a+2*x8+1))
theorem HUJ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (OA:3<=l/\l<=4):
  Flx H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (SB 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl OA.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OE az sz rz
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=OC tt0
 have f8:0<=τ:=OC ht
 have f9:0<=i:=OC hn
 have MX:0<=m:=OC mn
 have Pt:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=OC dv
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 4 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 4 τ)-τ+4:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=7-τ\/0<=τ-9\/0<=(SB 4 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have MQ : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have Om:0<=a-1/\0<=-(a-1):=OC sim
 have Uw:0<=τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=OC dv
 have VQ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC az
 have Xt:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC sz
 have PA:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=OC hrz
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have gC : (SB 4 τ) = 8*(τ/8):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=OB
 have g2:(a%2)=a-2*(a/2):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Flx
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC hrz
 .exact OC f6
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
 .exact OC Om
 .exact OC Uw
 .exact OC VQ
 .exact OC Xt
 .exact OC PA
 .exact OC ALO
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g6
 .exact OC g9
def Fly (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-a+x1+2*x2/\0<=a-x1-2*x2))/\
  ((0<=x1/\0<=-x1+1))/\
  ((0<=a-x1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
  ((0<=τ))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=-2*x3+τ/\0<=2*x3-τ))/\
  ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<=xC))/\
  ((0<=xC-τ+4))/\
  ((0<=-τ+7)\/(0<=τ-9)\/(0<=xC-τ))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=-4*x5+τ/\0<=4*x5-τ))/\
  ((0<=a-2*x6+y+ρ-2*τ/\0<=-a+2*x6-y-ρ+2*τ))/\
  ((0<=t-2*x7/\0<=-t+2*x7))/\
  ((0<=a+t-4*x8+y+ρ-2*τ/\0<=-a-t+4*x8-y-ρ+2*τ))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=4*x5-τ/\0<=-4*x5+τ))/\
  ((0<=8*x9-xC/\0<=-8*x9+xC))/\
  ((0<=a-x1-2*x2/\0<=-a+x1+2*x2))/\
  ((0<=a-2*x2/\0<=-a+2*x2+1))/\
  ((0<=t-2*x7/\0<=-t+2*x7+1))/\
  ((0<=-8*x9+τ/\0<=8*x9-τ+7))
theorem HUK {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (OA:3<=l/\l<=4):
  Fly H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (SB 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.ADk
 have mh:=s.mid (by decide)
 have AwT:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,OJ,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl OA.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=OE az sz rz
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
 have Rc:0<=(SB 4 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 4 τ)-τ+4:=by unfold SB W5;split_ifs<;>omega
 have OO:0<=7-τ\/0<=τ-9\/0<=(SB 4 τ)-τ:=by unfold SB W5;split_ifs<;>omega
 have W8:0<=y/\0<=1-y:=OD yl yh
 have MQ:0<=-τ\/0<=-y:=OC yu
 have Qb:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=OC AwT
 have yQ:0<=τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=OC dv
 have XJ:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OC az
 have Zc:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=OC sz
 have Xc:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=OC hrz
 have ALO : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.ADk;clear * - xx;omega
 have gdv:τ=4*(τ/4):=OC dv
 have gC : (SB 4 τ) = 8*(τ/8):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g2:(a%2)=a-2*(a/2):=OB
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g8:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g10:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=OB
 unfold Fly
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC Qb
 .exact OC yQ
 .exact OC XJ
 .exact OC Zc
 .exact OC Xc
 .exact OC ALO
 .exact OC gdv
 .exact OC gC
 .exact OC g2
 .exact OC g3
 .exact OC g8
 .exact OC g10
def GUB (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=τ))/\
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
  ((0<=a-2*x5/\0<=-a+2*x5+1))
theorem Idv {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUB H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 have ANa:0<=τ:=by exact s.ht
 have ADO: 0<=3-τ\/0<=τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g3:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUB
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC ANa
 .exact OC ADO
 .exact OC g1
 .exact OC g3
 .exact OC g6
def GUC (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=-4*x8+τ/\0<=4*x8-τ+3))
theorem Idw {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUC H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have PA:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=OD d pos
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
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold GUC
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC g9
def GUD (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))
theorem Idy {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUD H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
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
 have gdv:τ=2*(τ/2):=OC dv
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUD
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC gdv
 .exact OC g1
 .exact OC g2
def GUE (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=τ))/\
  ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<=a-2*x4/\0<=-a+2*x4+1))
theorem Idz {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUE H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\0<=-(a-1):=OC sim
 have Vu:0<=φ+1:=OC ASJ
 have kG:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).first OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ANa:0<=τ:=by exact s.ht
 have g1:(a%2)=a-2*(a/2):=OB
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold GUE
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f4
 .exact OC f6
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC MQ
 .exact OC RF
 .exact OC Vu
 .exact OC kG
 .exact OC ANa
 .exact OC g1
 .exact OC g5
def GUF (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
theorem Id0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=0):
  GUF H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have MQ:0<=y/\0<=1-y:=OD yl yh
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
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 unfold GUF
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC g1
 .exact OC g2
 .exact OC g3
 .exact OC g4
def HZd (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
  ((0<=x0/\0<=-x0+1))/\
  ((0<=a-x0))/\
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=a))/\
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
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))
theorem LV2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZd H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 have ADO : 0<=3-τ\/0<= τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 unfold HZd
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC ADO
def HZe (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=4*x6-xC/\0<=-4*x6+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))
theorem LV3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZe H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 unfold HZe
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g5
 .exact OC g6
def HZf (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=-τ+3)\/(0<=τ-5)\/(0<=xC-τ))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=t-2*x4/\0<=-t+2*x4+1))/\
  ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))
theorem LV4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZf H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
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
 have ADO : 0<=3-τ\/0<= τ-5\/0<=(SB 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold SB W5;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=OB
 unfold HZf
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
 .exact OC ADO
 .exact OC g1
 .exact OC g2
 .exact OC g5
 .exact OC g7
def HZg (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
  ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
  ((0<=i))/\
  ((0<=m))/\
  ((0<=H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<=xC))/\
  ((0<=xC-τ+2))/\
  ((0<=y/\0<=-y+1))/\
  ((0<=a-1/\0<=-a+1))/\
  ((0<=φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
  ((0<=τ))/\
  ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<=a-2*x4/\0<=-a+2*x4+1))
theorem LV5 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZg H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 have Mv:0<=H:=OC mh
 have Qf:0<=(8*a+20*ρ-8*τ)-16:=OC d
 have Rc:0<=(SB 2 τ):=by unfold SB W5;split_ifs<;>omega
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have RF:0<=a-1/\0<=-(a-1):=OC sim
 have Vu:0<=φ+1:=OC ASJ
 have kG:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear * - info OA ha;by_cases eq:uiu a ρ τ y t
  .have ZI:=(info.ZI eq).second OA
   simp only[zz,AIO,AT2,ufA] at ZI
   omega
  unfold uiu ufA at eq
  omega
 have ANa:0<=τ:=by exact s.ht
 have g1:(a%2)=a-2*(a/2):=OB
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold HZg
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact OC f6
 .exact OC f9
 .exact OC MX
 .exact OC Mv
 .exact OC Qf
 .exact OC Rc
 .exact OC TZ
 .exact OC MQ
 .exact OC RF
 .exact OC Vu
 .exact OC kG
 .exact OC ANa
 .exact OC g1
 .exact OC g5
def HZh (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ))/\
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
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<=t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))
theorem LV6 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:j=1):
  HZh H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 have TZ:0<=(SB 2 τ)-τ+2:=by unfold SB W5;split_ifs<;>omega
 have MQ:0<=y/\0<=1-y:=OD yl yh
 have Ko:0<=-τ\/0<=-y:=OC yu
 have RF:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=OC OJ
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
 have gdv:τ=2*(τ/2):=OC dv
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=OB
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=OB
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 unfold HZh
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC RF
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
 .exact OC gdv
 .exact OC gC
 .exact OC g1
 .exact OC g2
 .exact OC g4
 .exact OC g5
 .exact OC g6
 .exact OC g8
def Flp (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<=a-x0-2*x8/\0<=-a+x0+2*x8))/\
  ((0<=a+t-4*x4+y+ρ-2*τ/\0<=-a-t+4*x4-y-ρ+2*τ+3))/\
  ((0<=t-2*x6/\0<=-t+2*x6+1))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))/\
  ((0<=a-2*x8/\0<=-a+2*x8+1))
theorem HUB {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Flp H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 have gC : (SB 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold SB W5; split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=OB
 have g5:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=OB
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=OB
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=OB
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=OB
 unfold Flp
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC gC
 .exact OC g1
 .exact OC g5
 .exact OC g7
 .exact OC g8
 .exact OC g9
def Flq (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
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
theorem HUC {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Flq H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 unfold Flq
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
def Flr (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ):Prop:=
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
  ((0<=a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+τ/\0<=2*x3-τ+1))
theorem HUD {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Flr H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (SB 2 τ) y ρ τ φ:=by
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
 have g4:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=OB
 unfold Flr
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .exact OC g4
def Fls (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
theorem HUE {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Fls H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (SB 2 τ) y ρ τ φ:=by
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
 unfold Fls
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
def Flt (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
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
theorem HUF {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:AJC j a ρ τ y t φ) (OA:2<=j):
  Flt H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (SB 2 τ) y ρ τ φ:=by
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
 unfold Flt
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
end ProximityPrize.SubmissionBinaryLower.ufn.vA
