import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" => (by clear * - ;omega)
local notation:max "Q2" h:max g:max => (by clear * - h g;omega)
local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open Polynomial ubl lY lY.kA u1R
open ubQ Fl Hv VE
open ujA sY
open BetaKernel.aBJ ubQ.ajb
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 12500000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] jF
variable {D:kA}{S:pX D}{p q r:Fld[X]}
variable {data:alJ S p q r}{g:Fld}
def Ce(h τ:ℤ):ℤ:=if τ%(2*h)=0/\0<=τ then τ else BG h τ
lemma jdH{D:kA}{S:pX D}{p q r:Fld[X]}
  {data:alJ S p q r}(F:aqF data)(s:Finset L):
  8*(∑ x∈s,Ce F.order (agn data x)) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have l (p:Fld[X])(pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have m:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=cNf (F.d0.map jK) (F.e0.map jK)
   (l _ F.d_nonzero) (l _ F.e_nonzero) (by rw[m];exact l _ F.derivative_nonzero) s
 rw[m,natDegree_map_eq_of_injective (jK).injective] at b
 have d:(0:ℤ)<F.order:=by exact_mod_cast F.bZK
 have h (x:L)(_:x∈s):
   Ce F.order (agn data x) <=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.epM]
  generalize (F.d0.map jK).rootMultiplicity x=n
  unfold Ce
  split_ifs with f
  ·obtain⟨c,hc⟩:=Int.dvd_of_emod_eq_zero f.1
   have z:(n:ℤ)=2*c:=mul_left_cancel₀ d.ne' (by linarith only[hc])
   have y:(n:ℤ)%2=0:=by omega
   simp[y]
  unfold BG
  split_ifs with e v
  · have k:(n:ℤ)=2:=mul_left_cancel₀ d.ne' (e.trans (mul_comm _ _))
    rw[k];norm_num
  · have k:(n:ℤ)=4:=by
      obtain⟨h₂,h₈⟩:=v
      rw[h₂] at h₈
      omega
    rw[k,v.1];norm_num
  refine max_le (mul_nonneg d.le oT) ?_
  rw[<- mul_sub_one]
  exact mul_le_mul_of_nonneg_left oT d.le
 have a:=Finset.sum_le_sum h
 rw[<-Finset.mul_sum] at a
 have u:=a.trans (mul_le_mul_of_nonneg_left b d.le)
 have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap
 have t:8*F.order=2^(F.j+3):=by unfold aqF.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[t];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c
  rw[e,<- Nat.mul_assoc]
  exact c.trans (Nat.add_le_add_left w _)
 have o:8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only[u,o]
def c1p(p:KP)(r:tK)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (Ce h τ) φ+r.node k+(r.i*i+r.m*m)
def a9E(p:KP)(r:tK)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 cel a ρ τ->aa8 j a ρ τ y t φ ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (Ce h τ) φ+r.node k+(r.i*i+r.m*m)
def ado(r:tK)(a Di W n0 n1 v den E i m:ℤ):Prop:=
 4*(a*262144+10000000+r.den*den)<=
  (16000000+Di)*W+(4*r.z+Di)*n0+(4*r.o+Di)*n1-
  4*r.v*v+4*r.i*i+4*r.m*m-4*r.e*E
end ufn.Nq
namespace ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def ccv(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-x0/\0<=x0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x1/\0 <=-x1+1)) /\
 ((0<=a-x1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+12)) /\
 ((0<=b)) /\
 ((0<=b-τ+4)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0 <=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6)) /\
 ((0<=a+t-4*x7+y+ρ-2*τ /\ 0 <=-a-t+4*x7-y-ρ+2*τ)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=4*x4-τ /\ 0 <=-4*x4+τ)) /\
 ((0<=8*x8-b/\0 <=-8*x8+b)) /\
 ((0<=a+t-x0-4*x7+y+ρ-2*τ /\ 0 <=-a-t+x0+4*x7-y-ρ+2*τ)) /\
 ((0<=a-x1-2*x9/\0 <=-a+x1+2*x9)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ+1)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6+1)) /\
 ((0<=a+t-4*x7+y+ρ-2*τ /\ 0 <=-a-t+4*x7-y-ρ+2*τ+3)) /\
 ((0 <=-8*x8+τ /\ 0<=8*x8-τ+7)) /\
 ((0<=a-2*x9/\0 <=-a+2*x9+1))
lemma cRm{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m)(j:(4:ℤ)∣τ)
 (Q:3<=l/\l<=4):
  ccv H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (Ce 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have R:=s.intt
 have mh:=s.low oQ
 have k:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have f:=s.fl Q.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have g:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have S (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at S
 have T:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have U:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have V:0<=(a%2)/\0<=1-(a%2):=by omega
 have W:0<=a-(a%2):=Q0 ha
 have F:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 R
 have f7:0<=a:=Q0 ha
 have f9:0<=i:=Q0 hn
 have n:0<=m:=Q0 mn
 have o:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 j
 have p:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have q:0<=H+1:=Q0 mh
 have r:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have u:0<=(Ce 4 τ):=by unfold Ce BG;split_ifs<;>omega
 have v:0<=(Ce 4 τ)-τ+4:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have x:0<=y/\0<=1-y:=by clear*-k;split_ifs at k<;>omega
 have A:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-k;split_ifs at k<;>omega
 have B:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=Q0 S
 have C:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have D:0<=τ-4*(τ/4)/\0 <=-(τ-4*(τ/4)):=Q0 j
 have E:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 az
 have G:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 sz
 have J:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=Q0 g
 have K:0<=(Ce 4 τ):=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>omega
 have c:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have e:0<=τ:=by exact s.ht
 have b:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>omega
 have O:0<=τ:=by exact s.ht
 have N:τ=4*(τ/4):=Q0 j
 have gC:(Ce 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-j gq;unfold Ce BG;split_ifs<;>omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=Q1
 have g2:(a%2)=a-2*(a/2):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g6:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g9:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=Q1
 have M:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold ccv
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-g;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f7;omega
 ·clear*-f9;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-b;omega
 ·clear*-O;omega
 ·clear*-N;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
 ·clear*-M;omega
def ccw(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-x0/\0<=x0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x1+2*x2/\0<=a-x1-2*x2)) /\
 ((0<=x1/\0 <=-x1+1)) /\
 ((0<=a-x1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ)) /\
 ((0 <=-2*x4+ρ /\ 0<=2*x4-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+8)) /\
 ((0<=b)) /\
 ((0<=b-τ+4)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0 <=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11)) /\
 ((0 <=-a+1)\/(0 <=-H)\/(0 <= -τ+3)\/(0<=i-1)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ)) /\
 ((0<=a-2*x6+y+ρ-2*τ /\ 0 <=-a+2*x6-y-ρ+2*τ)) /\
 ((0<=t-2*x7/\0 <=-t+2*x7)) /\
 ((0<=a+t-4*x8+y+ρ-2*τ /\ 0 <=-a-t+4*x8-y-ρ+2*τ)) /\
 ((0 <=-a-t+2*x9-y-ρ+2*τ /\ 0<=a+t-2*x9+y+ρ-2*τ)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0 <= -τ+7)\/(0<=t+x9)\/(0<=t-4*x10+x9/\0 <=-t+4*x10-x9)) /\
 ((0<=τ-5)\/(0 <= -τ+3)\/(0<=a-4)\/(0 <=-a+2)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0<=H-5)\/(0 <=-H+3)\/(0<=m-1)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=4*x5-τ /\ 0 <=-4*x5+τ)) /\
 ((0<=8*x11-b/\0 <=-8*x11+b)) /\
 ((0<=a+t-x0-4*x8+y+ρ-2*τ /\ 0 <=-a-t+x0+4*x8-y-ρ+2*τ)) /\
 ((0<=a-x1-2*x2/\0 <=-a+x1+2*x2)) /\
 ((0<=a-2*x2/\0 <=-a+2*x2+1)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ+1)) /\
 ((0 <=-2*x4+ρ /\ 0<=2*x4-ρ+1)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ+3)) /\
 ((0<=a-2*x6+y+ρ-2*τ /\ 0 <=-a+2*x6-y-ρ+2*τ+1)) /\
 ((0<=t-2*x7/\0 <=-t+2*x7+1)) /\
 ((0<=a+t-4*x8+y+ρ-2*τ /\ 0 <=-a-t+4*x8-y-ρ+2*τ+3)) /\
 ((0<=a+t-2*x9+y+ρ-2*τ /\ 0 <=-a-t+2*x9-y-ρ+2*τ+1)) /\
 ((0<=t-4*x10+x9/\0 <=-t+4*x10-x9+3)) /\
 ((0 <=-8*x11+τ /\ 0<=8*x11-τ+7))
lemma cRn{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m)(k:(4:ℤ)∣τ)
 (b:3<=l/\l<=4):
  ccw H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) ((t+(a+y+ρ-2*τ+t)/2)/4) (τ/8) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ+t)/2) (Ce 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wb:=s.intt
 have mh:=s.low oQ
 have n:=s.node oQ
 have wa:=s.one rfl
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have f:=s.fl b.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have c:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hit (h₀:τ=4)(h₁:a=3)(h₂:ρ=0)(h₃:H=4):1<=m:=s.hit rfl h₀ h₁ h₂ h₃ b.1 b.2
 have afX (h₀:8<=τ)(h₁:8*a+20*ρ-8*τ= -8)(h₂:t+((a+y+ρ-2*τ+t)/2)<0):
   (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.afX b.2 h₀ (.inl ⟨rfl,h₁⟩)).odd b.1 h₂
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wb
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have p:0<=m:=Q0 mn
 have q:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 k
 have r:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have u:0<=H+1:=Q0 mh
 have v:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have w:0<=(Ce 4 τ):=by unfold Ce BG;split_ifs<;>omega
 have x:0<=(Ce 4 τ)-τ+4:=by unfold Ce BG;split_ifs<;>omega
 have z:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have A:0<=y/\0<=1-y:=by clear*-n;split_ifs at n<;>omega
 have B:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-n;split_ifs at n<;>omega
 have C:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 hp
 have D:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have E:0<=1-a\/0 <=-H\/0<=3-τ \/ 0<=i-1:=Q0 wa
 have G:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q2 d pos
 have J:0<=τ-4*(τ/4)/\0 <=-(τ-4*(τ/4)):=Q0 k
 have K:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 az
 have M:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 sz
 have N:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=Q0 c
 have O:0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t/\0 <=-(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t):=Q0 c
 have P:0<=(8*a+20*ρ-8*τ)+7\/0<=7-τ \/ 0<=t+((a+y+ρ-2*τ+t)/2)\/0<=t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2):=Q2 afX d
 have Q:0<=τ-(5)\/0<=(3)-τ \/ 0<=a-(4)\/0<=(2)-a\/0<=ρ-(1)\/0<=(-1)-ρ \/ 0<=H-(5)\/0<=(3)-H\/0<=m-1:=Q0 hit
 have R:0<=(Ce 4 τ):=by have F:=s.ht;clear*-F;unfold Ce BG;split_ifs<;>omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have j:0<=τ:=by exact s.ht
 have e:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by have F:=s.ht;clear*-F;unfold Ce BG;split_ifs<;>omega
 have W:0<=τ:=by exact s.ht
 have V:τ=4*(τ/4):=Q0 k
 have gC:(Ce 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-k gq;unfold Ce BG;split_ifs<;>omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=Q1
 have g2:(a%2)=a-2*(a/2):=Q1
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g4:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g5:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g6:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g7:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g8:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g9:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have S:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have T:0<=(t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=3-((t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)):=Q1
 have U:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=Q1
 unfold ccw
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-c;omega
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-g;omega
 ·clear*-j;omega
 ·clear*-e;omega
 ·clear*-W;omega
 ·clear*-V;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
def ccx(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 b c y ρ τ φ:ℤ):Prop:=
 ((0 <=-x0/\0<=x0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x1/\0 <=-x1+1)) /\
 ((0<=a-x1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=c)) /\
 ((0<=c-τ+4)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=c-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0 <=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ)) /\
 ((0 <=-a/\0 <=-b)\/(0<=a-1/\0<=b-1/\0 <=-b+1)) /\
 ((0 <=-b+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6)) /\
 ((0<=a+t-4*x7+y+ρ-2*τ /\ 0 <=-a-t+4*x7-y-ρ+2*τ)) /\
 ((0<=c)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=c-τ)) /\
 ((0<=τ)) /\
 ((0<=4*x4-τ /\ 0 <=-4*x4+τ)) /\
 ((0<=8*x8-c/\0 <=-8*x8+c)) /\
 ((0 <=-a/\0 <=-b/\0<=b)\/(0<=a-1/\0 <=-b+1/\0<=b-1)) /\
 ((0<=a+t-x0-4*x7+y+ρ-2*τ /\ 0 <=-a-t+x0+4*x7-y-ρ+2*τ)) /\
 ((0<=a-x1-2*x9/\0 <=-a+x1+2*x9)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ+1)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6+1)) /\
 ((0<=a+t-4*x7+y+ρ-2*τ /\ 0 <=-a-t+4*x7-y-ρ+2*τ+3)) /\
 ((0 <=-8*x8+τ /\ 0<=8*x8-τ+7)) /\
 ((0<=a-2*x9/\0 <=-a+2*x9+1))
lemma cRo{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m)(h:(4:ℤ)∣τ)
 (Q:3<=l/\l<=4):
  ccx H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have R:=s.intt
 have mh:=s.mid oQ
 have j:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl Q.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have g:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hp:=s.umi
 have S:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have T:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have U:0<=(a%2)/\0<=1-(a%2):=by omega
 have V:0<=a-(a%2):=Q0 ha
 have W:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 R
 have F:0<=a:=Q0 ha
 have f9:0<=i:=Q0 hn
 have k:0<=m:=Q0 mn
 have n:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 h
 have o:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have p:0<=H:=Q0 mh
 have q:0<=(8*a+20*ρ-8*τ):=Q0 d
 have r:0<=(Ce 4 τ):=by unfold Ce BG;split_ifs<;>omega
 have u:0<=(Ce 4 τ)-τ+4:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=y/\0<=1-y:=by clear*-j;split_ifs at j<;>omega
 have x:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-j;split_ifs at j<;>omega
 have z:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 hp
 have A:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have B:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have C:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have D:0<=τ-4*(τ/4)/\0 <=-(τ-4*(τ/4)):=Q0 h
 have E:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 az
 have G:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 sz
 have J:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=Q0 g
 have K:0<=(Ce 4 τ):=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>omega
 have c:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have e:0<=τ:=by exact s.ht
 have b:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by have P:=s.ht;clear*-P;unfold Ce BG;split_ifs<;>omega
 have O:0<=τ:=by exact s.ht
 have N:τ=4*(τ/4):=Q0 h
 have gC:(Ce 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-h gq;unfold Ce BG;split_ifs<;>omega
 have gA:a<=0/\(if (1:ℤ)<=a then (1:ℤ) else 0)=0\/1<=a/\(if (1:ℤ)<=a then (1:ℤ) else 0)=1:=by clear*-;split_ifs<;>omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=Q1
 have g2:(a%2)=a-2*(a/2):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g6:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g9:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=Q1
 have M:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold ccx
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-g;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f9;omega
 ·clear*-k;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-b;omega
 ·clear*-O;omega
 ·clear*-N;omega
 ·clear*-gC;omega
 ·clear*-gA;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
 ·clear*-M;omega
def ccy(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-x0/\0<=x0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x1/\0 <=-x1+1)) /\
 ((0<=a-x1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ-16)) /\
 ((0<=b)) /\
 ((0<=b-τ+4)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=a-1/\0 <=-a+1)) /\
 ((0 <=-4*x3+τ /\ 0<=4*x3-τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5)) /\
 ((0<=a+t-4*x6+y+ρ-2*τ /\ 0 <=-a-t+4*x6-y-ρ+2*τ)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=4*x3-τ /\ 0 <=-4*x3+τ)) /\
 ((0<=8*x7-b/\0 <=-8*x7+b)) /\
 ((0<=a+t-x0-4*x6+y+ρ-2*τ /\ 0 <=-a-t+x0+4*x6-y-ρ+2*τ)) /\
 ((0<=a-x1-2*x8/\0 <=-a+x1+2*x8)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-4*x3+τ /\ 0<=4*x3-τ+3)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=a+t-4*x6+y+ρ-2*τ /\ 0 <=-a-t+4*x6-y-ρ+2*τ+3)) /\
 ((0 <=-8*x7+τ /\ 0<=8*x7-τ+7)) /\
 ((0<=a-2*x8/\0 <=-a+2*x8+1))
lemma cRp{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m)(h:(4:ℤ)∣τ)
 (K:3<=l/\l<=4):
  ccy H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (Ce 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have M:=s.intt
 have mh:=s.mid oQ
 have j:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl K.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have g:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have N:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have O:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have P:0<=(a%2)/\0<=1-(a%2):=by omega
 have Q:0<=a-(a%2):=Q0 ha
 have R:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 M
 have S:0<=τ:=Q0 ht
 have T:0<=i:=Q0 hn
 have k:0<=m:=Q0 mn
 have n:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 h
 have o:0<=H:=Q0 mh
 have p:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have q:0<=(Ce 4 τ):=by unfold Ce BG;split_ifs<;>omega
 have r:0<=(Ce 4 τ)-τ+4:=by unfold Ce BG;split_ifs<;>omega
 have u:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=by clear*-j;split_ifs at j<;>omega
 have w:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-j;split_ifs at j<;>omega
 have x:0<=a-1/\0 <=-(a-1):=Q0 sim
 have z:0<=τ-4*(τ/4)/\0 <=-(τ-4*(τ/4)):=Q0 h
 have A:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 az
 have B:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 sz
 have C:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=Q0 g
 have D:0<=(Ce 4 τ):=by have J:=s.ht;clear*-J;unfold Ce BG;split_ifs<;>omega
 have c:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have e:0<=τ:=by exact s.ht
 have b:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by have J:=s.ht;clear*-J;unfold Ce BG;split_ifs<;>omega
 have G:0<=τ:=by exact s.ht
 have E:τ=4*(τ/4):=Q0 h
 have gC:(Ce 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-h gq;unfold Ce BG;split_ifs<;>omega
 have U:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=Q1
 have V:(a%2)=a-2*(a/2):=Q1
 have W:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have F:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g8:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=Q1
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold ccy
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-g;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-k;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-b;omega
 ·clear*-G;omega
 ·clear*-E;omega
 ·clear*-gC;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
def ccz(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-x0/\0<=x0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x1+2*x2/\0<=a-x1-2*x2)) /\
 ((0<=x1/\0 <=-x1+1)) /\
 ((0<=a-x1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ)) /\
 ((0 <=-2*x4+ρ /\ 0<=2*x4-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=b)) /\
 ((0<=b-τ+4)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ)\/(0 <=-y)) /\
 ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ)) /\
 ((0 <= -τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=H-a)) /\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0 <=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ)) /\
 ((0<=a-2*x6+y+ρ-2*τ /\ 0 <=-a+2*x6-y-ρ+2*τ)) /\
 ((0<=t-2*x7/\0 <=-t+2*x7)) /\
 ((0<=a+t-4*x8+y+ρ-2*τ /\ 0 <=-a-t+4*x8-y-ρ+2*τ)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=4*x5-τ /\ 0 <=-4*x5+τ)) /\
 ((0<=8*x9-b/\0 <=-8*x9+b)) /\
 ((0<=a+t-x0-4*x8+y+ρ-2*τ /\ 0 <=-a-t+x0+4*x8-y-ρ+2*τ)) /\
 ((0<=a-x1-2*x2/\0 <=-a+x1+2*x2)) /\
 ((0<=a-2*x2/\0 <=-a+2*x2+1)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ+1)) /\
 ((0 <=-2*x4+ρ /\ 0<=2*x4-ρ+1)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ+3)) /\
 ((0<=a-2*x6+y+ρ-2*τ /\ 0 <=-a+2*x6-y-ρ+2*τ+1)) /\
 ((0<=t-2*x7/\0 <=-t+2*x7+1)) /\
 ((0<=a+t-4*x8+y+ρ-2*τ /\ 0 <=-a-t+4*x8-y-ρ+2*τ+3)) /\
 ((0 <=-8*x9+τ /\ 0<=8*x9-τ+7))
lemma cRq{l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m)(j:(4:ℤ)∣τ)
 (P:3<=l/\l<=4):
  ccz H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (Ce 4 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have Q:=s.intt
 have mh:=s.mid oQ
 have b:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl P.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have h:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have R:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have S:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have T:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have U:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have V:0<=(a%2)/\0<=1-(a%2):=by omega
 have W:0<=a-(a%2):=Q0 ha
 have F:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 Q
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have k:0<=m:=Q0 mn
 have n:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 j
 have o:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have p:0<=H:=Q0 mh
 have q:0<=(8*a+20*ρ-8*τ):=Q0 d
 have r:0<=(Ce 4 τ):=by unfold Ce BG;split_ifs<;>omega
 have u:0<=(Ce 4 τ)-τ+4:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=y/\0<=1-y:=Q2 yl yh
 have x:0 <= -τ \/ 0 <=-y:=Q0 yu
 have z:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have A:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0<=H-a:=Q2 pos d
 have B:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 b
 have C:0<=τ-4*(τ/4)/\0 <=-(τ-4*(τ/4)):=Q0 j
 have D:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 az
 have E:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 sz
 have G:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=Q0 h
 have J:0<=(Ce 4 τ):=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>omega
 have e:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have g:0<=τ:=by exact s.ht
 have c:0<=7-τ \/ 0<=τ-9\/0<=(Ce 4 τ)-τ:=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>omega
 have N:0<=τ:=by exact s.ht
 have M:τ=4*(τ/4):=Q0 j
 have gC:(Ce 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-j gq;unfold Ce BG;split_ifs<;>omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=Q1
 have g2:(a%2)=a-2*(a/2):=Q1
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g4:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g5:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g6:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g7:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g8:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g9:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have K:0<=τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=Q1
 unfold ccz
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-h;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-k;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-e;omega
 ·clear*-g;omega
 ·clear*-c;omega
 ·clear*-N;omega
 ·clear*-M;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
 ·clear*-K;omega
def cRr(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-2*x2+ρ /\ 0<=2*x2-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+12)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ+φ)) /\
 ((0<=φ+1)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x4-b/\0 <=-4*x4+b)) /\
 ((0<=a-x0-2*x5/\0 <=-a+x0+2*x5)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0 <=-2*x2+ρ /\ 0<=2*x2-ρ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3)) /\
 ((0<=a-2*x5/\0 <=-a+2*x5+1))
lemma fSD{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(q:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(e:j=0):
  cRr H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have S:=s.intt
 have mh:=s.low oQ
 have p:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have b:=c.floor.first e
 unfold zz at b
 have T:0<=(a%2)/\0<=1-(a%2):=by omega
 have U:0<=a-(a%2):=Q0 ha
 have V:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 S
 have W:0<=a:=Q0 ha
 have F:0<=i:=Q0 hn
 have r:0<=m:=Q0 mn
 have u:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 q
 have v:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w:0<=H+1:=Q0 mh
 have x:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have A:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have B:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have C:0<=y/\0<=1-y:=by clear*-p;split_ifs at p<;>omega
 have D:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-p;split_ifs at p<;>omega
 have E:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have G:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have J:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have K:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=Q0 b
 have M:0<=φ+1:=Q0 b
 have N:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(c.law f).agX.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have O:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(c.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have P:0<=(Ce 2 τ):=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n:0<=τ:=by exact s.ht
 have g:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have R:0<=τ:=by exact s.ht
 have Q:τ=2*(τ/2):=Q0 q
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-q gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g3:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold cRr
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-R;omega
 ·clear*-Q;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def cRs(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+8)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0 <=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)) /\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1)) /\
 ((0<=8*a+20*ρ-8*τ+3)\/(0 <=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0 <= -τ-1)\/(0<=a-8)\/(0 <=-a+6)\/(0<=H-5)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ+φ)) /\
 ((0<=φ+1)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0<=t+x6-2*x7/\0 <=-t-x6+2*x7+1)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0 <=-a-t+2*x6-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x8-b/\0 <=-4*x8+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0<=t+x6-2*x7/\0 <=-t-x6+2*x7+1)) /\
 ((0 <=-4*x8+τ /\ 0<=4*x8-τ+3))
lemma fSE{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(r:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=0):
  cRs H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wd:=s.intt
 have mh:=s.low oQ
 have q:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have c:=b.floor.first e
 unfold zz at c
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 wd
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have u:0<=m:=Q0 mn
 have v:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 r
 have w:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have x:0<=H+1:=Q0 mh
 have z:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have A:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have B:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have C:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have D:0<=y/\0<=1-y:=by clear*-q;split_ifs at q<;>omega
 have E:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-q;split_ifs at q<;>omega
 have G:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 hp
 have J:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have K:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have M:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q2 d pos
 have N:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have O:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have P:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have Q:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=Q0 c
 have R:0<=φ+1:=Q0 c
 have S:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have T:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have U:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have V:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have W:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have F:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have wa:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n:0<=τ:=by exact s.ht
 have g:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have wc:0<=τ:=by exact s.ht
 have wb:τ=2*(τ/2):=Q0 r
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-r gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g8:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=Q1
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cRs
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-wc;omega
 ·clear*-wb;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
def cRt(H a i m t x0 x1 x2 x3 x4 b c y ρ τ φ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=c)) /\
 ((0<=c-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0 <=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ)) /\
 ((0 <=-a/\0 <=-b)\/(0<=a-1/\0<=b-1/\0 <=-b+1)) /\
 ((0 <=-b+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ+φ)) /\
 ((0<=φ+1)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0<=c)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=c-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=c-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x4-c/\0 <=-4*x4+c)) /\
 ((0 <=-a/\0 <=-b/\0<=b)\/(0<=a-1/\0 <=-b+1/\0<=b-1)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3))
lemma fSF{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(p:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=0):
  cRt H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have S:=s.intt
 have mh:=s.mid oQ
 have o:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have c:=b.floor.first e
 unfold zz at c
 have T:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have U:0<=(a%2)/\0<=1-(a%2):=by omega
 have V:0<=a-(a%2):=Q0 ha
 have W:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 S
 have F:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have q:0<=m:=Q0 mn
 have r:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 p
 have u:0<=H:=Q0 mh
 have v:0<=(8*a+20*ρ-8*τ):=Q0 d
 have w:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have x:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have z:0<=y/\0<=1-y:=by clear*-o;split_ifs at o<;>omega
 have A:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-o;split_ifs at o<;>omega
 have B:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 hp
 have C:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have D:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have E:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have G:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have J:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=Q0 c
 have K:0<=φ+1:=Q0 c
 have M:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have N:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have O:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have P:0<=(Ce 2 τ):=by have n:=s.ht;clear*-n;unfold Ce BG;split_ifs<;>omega
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have l:0<=τ:=by exact s.ht
 have g:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have n:=s.ht;clear*-n;unfold Ce BG;split_ifs<;>omega
 have h:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have n:=s.ht;clear*-n;unfold Ce BG;split_ifs<;>omega
 have R:0<=τ:=by exact s.ht
 have Q:τ=2*(τ/2):=Q0 p
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-p gq;unfold Ce BG;split_ifs<;>omega
 have gA:a<=0/\(if (1:ℤ)<=a then (1:ℤ) else 0)=0\/1<=a/\(if (1:ℤ)<=a then (1:ℤ) else 0)=1:=by clear*-;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cRt
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-R;omega
 ·clear*-Q;omega
 ·clear*-gC;omega
 ·clear*-gA;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
def cRu(H a i m t x0 x1 x2 x3 x4 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0 <=-x0+1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ-16)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=a-1/\0 <=-a+1)) /\
 ((0<=a-2*x2+y+ρ-2*τ+φ)) /\
 ((0<=φ+1)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x2-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x2+y+ρ-2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x2-y-ρ+2*τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x3-b/\0 <=-4*x3+b)) /\
 ((0<=a-x0-2*x4/\0 <=-a+x0+2*x4)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0<=a-2*x2+y+ρ-2*τ /\ 0 <=-a+2*x2-y-ρ+2*τ+1)) /\
 ((0 <=-4*x3+τ /\ 0<=4*x3-τ+3)) /\
 ((0<=a-2*x4/\0 <=-a+2*x4+1))
lemma fSG{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(r:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=0):
  cRu H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have Q:=s.intt
 have mh:=s.mid oQ
 have q:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have c:=b.floor.first e
 unfold zz at c
 have R:0<=(a%2)/\0<=1-(a%2):=by omega
 have S:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 Q
 have T:0<=i:=Q0 hn
 have u:0<=m:=Q0 mn
 have v:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 r
 have w:0<=H:=Q0 mh
 have x:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have z:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have A:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have B:0<=y/\0<=1-y:=by clear*-q;split_ifs at q<;>omega
 have C:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-q;split_ifs at q<;>omega
 have D:0<=a-1/\0<=-(a-1):=Q0 sim
 have E:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=Q0 c
 have G:0<=φ+1:=Q0 c
 have J:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have K:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have M:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have l:0<=τ:=by exact s.ht
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have n:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have P:=s.ha
  clear*-b P
  by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.1
   unfold zz at law;omega
  unfold uiu Sk at f;omega
 have g:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have h:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have O:0<=τ:=by exact s.ht
 have N:τ=2*(τ/2):=Q0 r
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-r gq;unfold Ce BG;split_ifs<;>omega
 have U:(a%2)=a-2*(a/2):=Q1
 have V:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have W:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have F:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold cRu
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-o;omega
 ·clear*-n;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-O;omega
 ·clear*-N;omega
 ·clear*-gC;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g5;omega
def cRv(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ)\/(0 <=-y)) /\
 ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ)) /\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0 <=-a)) /\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0 <=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ+φ)) /\
 ((0<=φ+1)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2)) /\
 ((0<=b)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x5-b/\0 <=-4*x5+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ+3))
lemma fSH{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(q:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(e:j=0):
  cRv H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have S:=s.intt
 have mh:=s.mid oQ
 have g:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have b:=c.floor.first e
 unfold zz at b
 have T:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have U:0<=(a%2)/\0<=1-(a%2):=by omega
 have V:0<=a-(a%2):=Q0 ha
 have W:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 S
 have F:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have r:0<=m:=Q0 mn
 have u:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 q
 have v:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w:0<=H:=Q0 mh
 have x:0<=(8*a+20*ρ-8*τ):=Q0 d
 have z:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have A:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have B:0<=y/\0<=1-y:=Q2 yl yh
 have C:0<=-τ\/0<=-y:=Q0 yu
 have D:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have E:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have p:=s.ht;clear*-d e0 p;omega
 have G:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 g
 have J:0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have K:0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=Q0 b
 have M:0<=φ+1:=Q0 b
 have N:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(c.law f).agX.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have O:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(c.law f).first e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have P:0<=(Ce 2 τ):=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n:0<=τ:=by exact s.ht
 have h:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have R:0<=τ:=by exact s.ht
 have Q:τ=2*(τ/2):=Q0 q
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-q gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cRv
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-R;omega
 ·clear*-Q;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def eAV(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+12)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2+1)) /\
 ((0<=t-2*x2+φ)) /\
 ((0<=φ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0 <=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ)) /\
 ((0<=b)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0 <=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x4-b/\0 <=-4*x4+b)) /\
 ((0<=a-x0-2*x5/\0 <=-a+x0+2*x5)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3)) /\
 ((0<=a-2*x5/\0 <=-a+2*x5+1))
lemma i4z{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(u:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(e:j=1):
  eAV H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wa:=s.intt
 have mh:=s.low oQ
 have v:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have b:=c.floor.second e
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wa
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have x:0<=m:=Q0 mn
 have A:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 u
 have B:0<=H+1:=Q0 mh
 have C:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have D:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have E:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have G:0<=y/\0<=1-y:=by clear*-v;split_ifs at v<;>omega
 have J:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-v;split_ifs at v<;>omega
 have K:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have M:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have N:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have O:0<=φ+t-2*(t/2):=Q0 b
 have P:0<=φ+1:=Q0 b
 have Q:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have R:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have S:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have T:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have U:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(c.law eq).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at eq
  omega
 have V:0<=(Ce 2 τ):=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have k:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 u
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have w:=s.intt;clear*-w;omega
 have n:0<=τ:=by exact s.ht
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have w:=c.floor.firstEven oT;unfold zz at w;clear*-w;omega
 have p:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have r (h:0<τ):=s.uv5 oQ h
  norm_num[ubQ.uhx,ubQ.ufX] at r
  clear*-r;omega
 have f:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have g:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have F:0<=τ:=by exact s.ht
 have W:τ=2*(τ/2):=Q0 u
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-u gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g3:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold eAV
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-x;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-F;omega
 ·clear*-W;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def eAW(H a i m t x0 x1 x2 x3 x4 x5 x6 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+8)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0 <=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)) /\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1)) /\
 ((0<=8*a+20*ρ-8*τ+3)\/(0 <=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0 <= -τ-1)\/(0<=a-8)\/(0 <=-a+6)\/(0<=H-5)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=t-2*x5+φ)) /\
 ((0<=φ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0 <=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ)) /\
 ((0<=b)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x6-b/\0 <=-4*x6+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0 <=-4*x6+τ /\ 0<=4*x6-τ+3))
lemma i4A{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(r:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eAW H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wd:=s.intt
 have mh:=s.low oQ
 have u:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have c:=b.floor.second e
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wd
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have w:0<=m:=Q0 mn
 have x:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 r
 have z:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have A:0<=H+1:=Q0 mh
 have B:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have C:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have D:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have E:0<=y/\0<=1-y:=by clear*-u;split_ifs at u<;>omega
 have G:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-u;split_ifs at u<;>omega
 have J:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 hp
 have K:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have M:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have N:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q2 d pos
 have O:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have P:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 ze
 have Q:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have R:0<=φ+t-2*(t/2):=Q0 c
 have S:0<=φ+1:=Q0 c
 have T:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have U:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have V:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have W:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have F:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(b.law eq).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at eq
  omega
 have wa:0<=(Ce 2 τ):=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have k:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 r
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have v:=s.intt;clear*-v;omega
 have n:0<=τ:=by exact s.ht
 have p:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have v:=b.floor.firstEven oT;unfold zz at v;clear*-v;omega
 have f:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have g:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have q:=s.ht;clear*-q;unfold Ce BG;split_ifs<;>omega
 have wc:0<=τ:=by exact s.ht
 have wb:τ=2*(τ/2):=Q0 r
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-r gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g7:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold eAW
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-p;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-wc;omega
 ·clear*-wb;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
def eAX(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b c y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=c)) /\
 ((0<=c-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0 <=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ)) /\
 ((0 <=-a/\0 <=-b)\/(0<=a-1/\0<=b-1/\0 <=-b+1)) /\
 ((0 <=-b+1)) /\
 ((0<=8*a+20*ρ-8*τ-1)\/(0 <= -τ)\/(0<=H-a-1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0<=t-2*x4/\0 <=-t+2*x4+1)) /\
 ((0<=t-2*x4+φ)) /\
 ((0<=φ+1)) /\
 ((0<=a+t-2*x5+y+ρ-2*τ /\ 0 <=-a-t+2*x5-y-ρ+2*τ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=t+x5-2*x6/\0 <=-t-x5+2*x6+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0 <=-a-t+2*x5-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0 <=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ)) /\
 ((0<=c)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=c-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=c-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x7-c/\0 <=-4*x7+c)) /\
 ((0 <=-a/\0 <=-b/\0<=b)\/(0<=a-1/\0 <=-b+1/\0<=b-1)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0<=t-2*x4/\0 <=-t+2*x4+1)) /\
 ((0<=a+t-2*x5+y+ρ-2*τ /\ 0 <=-a-t+2*x5-y-ρ+2*τ+1)) /\
 ((0<=t+x5-2*x6/\0 <=-t-x5+2*x6+1)) /\
 ((0 <=-4*x7+τ /\ 0<=4*x7-τ+3))
lemma i4B{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(q:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eAX H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wf:=s.intt
 have mh:=s.mid oQ
 have r:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have c:=b.floor.second e
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wf
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have v:0<=m:=Q0 mn
 have w:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 q
 have x:0<=H:=Q0 mh
 have z:0<=(8*a+20*ρ-8*τ):=Q0 d
 have A:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have B:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have C:0<=y/\0<=1-y:=by clear*-r;split_ifs at r<;>omega
 have D:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-r;split_ifs at r<;>omega
 have E:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 hp
 have G:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have J:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have K:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have M:0<=(8*a+20*ρ-8*τ)-1\/0 <= -τ \/ 0<=H-a-1:=Q2 pos d
 have N:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 ze
 have O:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have P:0<=φ+t-2*(t/2):=Q0 c
 have Q:0<=φ+1:=Q0 c
 have R:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have S:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have T:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have U:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have V:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have W:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have F:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have wa:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have wb:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have wc:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have k:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 q
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have u:=s.intt;clear*-u;omega
 have n:0<=τ:=by exact s.ht
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have u:=b.floor.firstEven oT;unfold zz at u;clear*-u;omega
 have g:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have h:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have we:0<=τ:=by exact s.ht
 have wd:τ=2*(τ/2):=Q0 q
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-q gq;unfold Ce BG;split_ifs<;>omega
 have gA:a<=0/\(if (1:ℤ)<=a then (1:ℤ) else 0)=0\/1<=a/\(if (1:ℤ)<=a then (1:ℤ) else 0)=1:=by clear*-;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g6:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=Q1
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold eAX
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-wb;omega
 ·clear*-wc;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-we;omega
 ·clear*-wd;omega
 ·clear*-gC;omega
 ·clear*-gA;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
def eAY(H a i m t x0 x1 x2 x3 x4 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ-16)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=a-1/\0 <=-a+1)) /\
 ((0<=φ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0 <=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ)) /\
 ((0<=b)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x2+y+ρ-2*τ /\ 0 <=-a+2*x2-y-ρ+2*τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x3-b/\0 <=-4*x3+b)) /\
 ((0<=a-x0-2*x4/\0 <=-a+x0+2*x4)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0<=a-2*x2+y+ρ-2*τ /\ 0 <=-a+2*x2-y-ρ+2*τ+1)) /\
 ((0 <=-4*x3+τ /\ 0<=4*x3-τ+3)) /\
 ((0<=a-2*x4/\0 <=-a+2*x4+1))
lemma i4C{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(p:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eAY H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have R:=s.intt
 have mh:=s.mid oQ
 have q:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have c:=b.floor.second e
 have T:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have U:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have V:0<=(a%2)/\0<=1-(a%2):=by omega
 have W:0<=a-(a%2):=Q0 ha
 have F:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 R
 have f9:0<=i:=Q0 hn
 have u:0<=m:=Q0 mn
 have v:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 p
 have w:0<=H:=Q0 mh
 have x:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have z:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have A:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have B:0<=y/\0<=1-y:=by clear*-q;split_ifs at q<;>omega
 have C:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-q;split_ifs at q<;>omega
 have D:0<=a-1/\0 <=-(a-1):=Q0 sim
 have E:0<=φ+1:=Q0 c
 have G:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have J:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have K:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have M:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have N:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases S:uiu a ρ τ y t
  ·have law:=(b.law S).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at S
  omega
 have O:0<=(Ce 2 τ):=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have h:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 p
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have r:=s.intt;clear*-r;omega
 have l:0<=τ:=by exact s.ht
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have r:=b.floor.firstEven oT;unfold zz at r;clear*-r;omega
 have f:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have g:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have o:=s.ht;clear*-o;unfold Ce BG;split_ifs<;>omega
 have Q:0<=τ:=by exact s.ht
 have P:τ=2*(τ/2):=Q0 p
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-p gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g3:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g4:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold eAY
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f9;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-Q;omega
 ·clear*-P;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
def eAZ(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ)\/(0 <=-y)) /\
 ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ)) /\
 ((0 <= -τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0 <=-x0)\/(0 <= -ρ-2/\0<=3*a-8*τ)) /\
 ((0<=τ-2)\/(0 <= -τ)\/(0<=8*a+20*ρ-8*τ-5)\/(0 <=-8*a-20*ρ+8*τ+3)\/(0<=H-1)) /\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0 <=-a)) /\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0 <=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=t-2*x5+φ)) /\
 ((0<=φ+1)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0 <=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0 <=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ)) /\
 ((0<=b)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x7-b/\0 <=-4*x7+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0 <=-4*x7+τ /\ 0<=4*x7-τ+3))
lemma i4D{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(r:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eAZ H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wd:=s.intt
 have mh:=s.mid oQ
 have f:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have c:=b.floor.second e
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wd
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have v:0<=m:=Q0 mn
 have w:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 r
 have x:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have z:0<=H:=Q0 mh
 have A:0<=(8*a+20*ρ-8*τ):=Q0 d
 have B:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have C:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have D:0<=y/\0<=1-y:=Q2 yl yh
 have E:0 <= -τ \/ 0 <=-y:=Q0 yu
 have G:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have J:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=Q2 pos d
 have K:0<=τ-(2)\/0<=(0)-τ \/ 0<=(8*a+20*ρ-8*τ)-(5)\/0<=(3)-(8*a+20*ρ-8*τ)\/0<=H-1:=Q2 e1 mh
 have M:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0 <=-a:=by have q:=s.ht;clear*-d e0 q;omega
 have N:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 f
 have O:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 ze
 have P:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have Q:0<=φ+t-2*(t/2):=Q0 c
 have R:0<=φ+1:=Q0 c
 have S:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have T:0<=(3*a+1)-(3*a+1)/\0 <=-((3*a+1)-(3*a+1)):=by omega
 have U:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have V:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have W:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have F:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(b.law eq).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at eq
  omega
 have wa:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have k:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 r
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have u:=s.intt;clear*-u;omega
 have n:0<=τ:=by exact s.ht
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have u:=b.floor.firstEven oT;unfold zz at u;clear*-u;omega
 have g:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have h:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have wc:0<=τ:=by exact s.ht
 have wb:τ=2*(τ/2):=Q0 r
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-r gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold eAZ
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-wc;omega
 ·clear*-wb;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
def cuD(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-2*x2+ρ /\ 0<=2*x2-ρ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+12)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0 <=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)) /\
 ((0<=a+t-2*x3+y+ρ-2*τ /\ 0 <=-a-t+2*x3-y-ρ+2*τ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x3-2*x4/\0 <=-x3+2*x4+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0 <=-a-t+2*x3-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=x3)\/(0 <=-x3+2*x4)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0 <=-t+1)\/(0<=t-3)\/(0 <=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0 <=-y-1)\/(0<=y-2)) /\
 ((0<=b)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x7-b/\0 <=-4*x7+b)) /\
 ((0<=a-x0-2*x8/\0 <=-a+x0+2*x8)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0 <=-2*x2+ρ /\ 0<=2*x2-ρ+1)) /\
 ((0<=a+t-2*x3+y+ρ-2*τ /\ 0 <=-a-t+2*x3-y-ρ+2*τ+1)) /\
 ((0<=a+t-4*x4+y+ρ-2*τ /\ 0 <=-a-t+4*x4-y-ρ+2*τ+3)) /\
 ((0<=a-2*x5+y+ρ-2*τ /\ 0 <=-a+2*x5-y-ρ+2*τ+1)) /\
 ((0<=t-2*x6/\0 <=-t+2*x6+1)) /\
 ((0 <=-4*x7+τ /\ 0<=4*x7-τ+3)) /\
 ((0<=a-2*x8/\0 <=-a+2*x8+1))
lemma dzm{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(u:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  cuD H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have wd:=s.intt
 have mh:=s.low oQ
 have v:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wd
 have f7:0<=a:=Q0 ha
 have f9:0<=i:=Q0 hn
 have w:0<=m:=Q0 mn
 have x:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 u
 have A:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have B:0<=H+1:=Q0 mh
 have C:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have D:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have E:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have G:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have J:0<=y/\0<=1-y:=by clear*-v;split_ifs at v<;>omega
 have K:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-v;split_ifs at v<;>omega
 have M:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=Q0 hp
 have N:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have O:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have P:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have Q:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have R:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have S:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have T:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have U:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have V:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have W:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have F:0<=1-τ \/ 0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=b.bag c;clear*-q0;by_contra! we;apply q0<;>omega
 have wa:0<=(Ce 2 τ):=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have l:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 u
 have n:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have o:0<=τ:=by exact s.ht
 have p:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven oT;unfold zz at e;clear*-e;omega
 have q:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have g:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have wc:0<=τ:=by exact s.ht
 have wb:τ=2*(τ/2):=Q0 u
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-u gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g3:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g6:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold cuD
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f9;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-wc;omega
 ·clear*-wb;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
def cuE(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+8)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0 <=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0<=t-2*x4/\0 <=-t+2*x4)) /\
 ((0<=a+t-2*x5+y+ρ-2*τ /\ 0 <=-a-t+2*x5-y-ρ+2*τ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x5-2*x6/\0 <=-x5+2*x6+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0 <=-a-t+2*x5-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=x5)\/(0 <=-x5+2*x6)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0 <=-t+1)\/(0<=t-3)\/(0 <=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0 <=-y-1)\/(0<=y-2)) /\
 ((0<=b)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0<=t-2*x4/\0 <=-t+2*x4)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x7-b/\0 <=-4*x7+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0<=t-2*x4/\0 <=-t+2*x4+1)) /\
 ((0<=a+t-2*x5+y+ρ-2*τ /\ 0 <=-a-t+2*x5-y-ρ+2*τ+1)) /\
 ((0<=a+t-4*x6+y+ρ-2*τ /\ 0 <=-a-t+4*x6-y-ρ+2*τ+3)) /\
 ((0 <=-4*x7+τ /\ 0<=4*x7-τ+3))
lemma dzn{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(v:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  cuE H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wf:=s.intt
 have mh:=s.low oQ
 have w:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have te:=b.floor.secondEven c
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 wf
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have x:0<=m:=Q0 mn
 have z:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 v
 have A:0<=H+1:=Q0 mh
 have B:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have C:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have D:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have E:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have G:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have J:0<=y/\0<=1-y:=by clear*-w;split_ifs at w<;>omega
 have K:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-w;split_ifs at w<;>omega
 have M:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 hp
 have N:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have O:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q2 d pos
 have P:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 ze
 have Q:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 te
 have R:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have S:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have T:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have U:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have V:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have W:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have F:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have wa:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have wb:0<=1-τ \/ 0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=b.bag c;clear*-q0;by_contra! wg;apply q0<;>omega
 have wc:0<=(Ce 2 τ):=by have u:=s.ht;clear*-u;unfold Ce BG;split_ifs<;>omega
 have l:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 v
 have n:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have p:0<=τ:=by exact s.ht
 have q:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven oT;unfold zz at e;clear*-e;omega
 have r:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have g:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have u:=s.ht;clear*-u;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have u:=s.ht;clear*-u;unfold Ce BG;split_ifs<;>omega
 have we:0<=τ:=by exact s.ht
 have wd:τ=2*(τ/2):=Q0 v
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-v gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g6:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cuE
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-wb;omega
 ·clear*-wc;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-we;omega
 ·clear*-wd;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
def cuF(H a i m t x0 x1 x2 x3 x4 x5 b c y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=c)) /\
 ((0<=c-τ+2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=c-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0 <=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ)) /\
 ((0 <=-a/\0 <=-b)\/(0<=a-1/\0<=b-1/\0 <=-b+1)) /\
 ((0 <=-b+1)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0 <=-t+1)\/(0<=t-3)\/(0 <=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0 <=-y-1)\/(0<=y-2)) /\
 ((0<=c)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=c-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=c-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x3-τ /\ 0 <=-2*x3+τ)) /\
 ((0<=4*x5-c/\0 <=-4*x5+c)) /\
 ((0 <=-a/\0 <=-b/\0<=b)\/(0<=a-1/\0 <=-b+1/\0<=b-1)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2+1)) /\
 ((0 <=-2*x3+τ /\ 0<=2*x3-τ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0 <=-4*x5+τ /\ 0<=4*x5-τ+3))
lemma dzo{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(r:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  cuF H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have Q:=s.intt
 have mh:=s.mid oQ
 have q:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=b.floor.secondEven c
 have T:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have U:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have V:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have W:0<=(a%2)/\0<=1-(a%2):=by omega
 have F:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 Q
 have f7:0<=a:=Q0 ha
 have f9:0<=i:=Q0 hn
 have u:0<=m:=Q0 mn
 have v:0<=H:=Q0 mh
 have w:0<=(8*a+20*ρ-8*τ):=Q0 d
 have x:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have z:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have A:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have B:0<=y/\0<=1-y:=by clear*-q;split_ifs at q<;>omega
 have C:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-q;split_ifs at q<;>omega
 have D:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 hp
 have E:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have G:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have J:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have K:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 te
 have M:0<=1-τ \/ 0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have R:=b.bag c;clear*-R;by_contra! S;apply R<;>omega
 have N:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have h:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 r
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have l:0<=τ:=by exact s.ht
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven oT;unfold zz at e;clear*-e;omega
 have o:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have f:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have g:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have P:0<=τ:=by exact s.ht
 have O:τ=2*(τ/2):=Q0 r
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-r gq;unfold Ce BG;split_ifs<;>omega
 have gA:a<=0/\(if (1:ℤ)<=a then (1:ℤ) else 0)=0\/1<=a/\(if (1:ℤ)<=a then (1:ℤ) else 0)=1:=by clear*-;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g4:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cuF
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f9;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-P;omega
 ·clear*-O;omega
 ·clear*-gC;omega
 ·clear*-gA;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def cuG(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ-16)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0<=a-1/\0 <=-a+1)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0 <=-t+1)\/(0<=t-3)\/(0 <=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0 <=-y-1)\/(0<=y-2)) /\
 ((0<=b)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x1-τ /\ 0 <=-2*x1+τ)) /\
 ((0<=4*x4-b/\0 <=-4*x4+b)) /\
 ((0<=a-x0-2*x5/\0 <=-a+x0+2*x5)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0<=t-2*x2/\0 <=-t+2*x2+1)) /\
 ((0<=a-2*x3+y+ρ-2*τ /\ 0 <=-a+2*x3-y-ρ+2*τ+1)) /\
 ((0 <=-4*x4+τ /\ 0<=4*x4-τ+3)) /\
 ((0<=a-2*x5/\0 <=-a+2*x5+1))
lemma dzp{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(q:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  cuG H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have N:=s.intt
 have mh:=s.mid oQ
 have r:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have te:=b.floor.secondEven c
 have Q:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have R:0<=(a%2)/\0<=1-(a%2):=by omega
 have S:0<=a-(a%2):=Q0 ha
 have T:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 N
 have U:0<=τ:=Q0 ht
 have V:0<=i:=Q0 hn
 have u:0<=m:=Q0 mn
 have v:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 q
 have w:0<=H:=Q0 mh
 have x:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have z:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have A:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have B:0<=y/\0<=1-y:=by clear*-r;split_ifs at r<;>omega
 have C:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-r;split_ifs at r<;>omega
 have D:0<=a-1/\0 <=-(a-1):=Q0 sim
 have E:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 te
 have G:0<=1-τ \/ 0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have O:=b.bag c;clear*-O;by_contra! P;apply O<;>omega
 have J:0<=(Ce 2 τ):=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have h:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 q
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have l:0<=τ:=by exact s.ht
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven oT;unfold zz at e;clear*-e;omega
 have o:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have f:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have g:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have p:=s.ht;clear*-p;unfold Ce BG;split_ifs<;>omega
 have M:0<=τ:=by exact s.ht
 have K:τ=2*(τ/2):=Q0 q
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-q gq;unfold Ce BG;split_ifs<;>omega
 have W:(a%2)=a-2*(a/2):=Q1
 have F:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g3:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g5:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold cuG
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-M;omega
 ·clear*-K;omega
 ·clear*-gC;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def cuH(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=b)) /\
 ((0<=b-τ+2)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ)\/(0 <=-y)) /\
 ((0<=7*a+3*y+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ)) /\
 ((0 <= -τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0 <=-x0)\/(0 <= -ρ-2/\0<=3*a-8*τ)) /\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0 <=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=x6-2*x7/\0 <=-x6+2*x7+1)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0<=0/\0<=0)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0 <=-a-t+2*x6-y-ρ+2*τ)) /\
 ((0 <= -τ)\/(0 <=-t-1)\/(0 <=-a-ρ-6*τ+1)\/(0 <=-4*a-3*y-4*ρ-2)\/(0 <=-t+y-4*τ-1)\/(0 <=-a-t-ρ-2*τ-1)\/(0<=x6)\/(0 <=-x6+2*x7)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0 <=-t+1)\/(0<=t-3)\/(0 <=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0 <= -ρ-1)\/(0 <=-y-1)\/(0<=y-2)) /\
 ((0<=b)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5)) /\
 ((0 <= -τ+3)\/(0<=τ-5)\/(0<=b-τ)) /\
 ((0 <= -τ+7)\/(0<=τ-9)\/(0<=b-τ)) /\
 ((0<=τ)) /\
 ((0<=2*x2-τ /\ 0 <=-2*x2+τ)) /\
 ((0<=4*x8-b/\0 <=-4*x8+b)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=a-2*x4+y+ρ-2*τ /\ 0 <=-a+2*x4-y-ρ+2*τ+1)) /\
 ((0<=t-2*x5/\0 <=-t+2*x5+1)) /\
 ((0<=a+t-2*x6+y+ρ-2*τ /\ 0 <=-a-t+2*x6-y-ρ+2*τ+1)) /\
 ((0<=a+t-4*x7+y+ρ-2*τ /\ 0 <=-a-t+4*x7-y-ρ+2*τ+3)) /\
 ((0 <=-4*x8+τ /\ 0<=4*x8-τ+3))
lemma dzq{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(u:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  cuH H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have we:=s.intt
 have mh:=s.mid oQ
 have g:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=b.floor.firstEven oT
 unfold zz at ze
 have te:=b.floor.secondEven c
 have f0:0<=(8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ /\ 0 <=-((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0<=(a+y+ρ-2*τ)-a-y-ρ+2*τ /\ 0 <=-((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0<=(8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <=-((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=Q0 ha
 have f6:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 we
 have f7:0<=a:=Q0 ha
 have f8:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have v:0<=m:=Q0 mn
 have w:0<=τ-2*(τ/2)/\0 <=-(τ-2*(τ/2)):=Q0 u
 have x:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have z:0<=H:=Q0 mh
 have A:0<=(8*a+20*ρ-8*τ):=Q0 d
 have B:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have C:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have D:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have E:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have G:0<=y/\0<=1-y:=Q2 yl yh
 have J:0 <= -τ \/ 0 <=-y:=Q0 yu
 have K:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=Q0 Bk
 have M:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=Q2 pos d
 have N:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 g
 have O:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 ze
 have P:0<=t-2*(t/2)/\0 <=-(t-2*(t/2)):=Q0 te
 have Q:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have R:0<=((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <=-(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have S:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have T:0<=(4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <=-((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have U:0<=(t+4*τ-y)-(t+4*τ-y)/\0 <=-((t+4*τ-y)-(t+4*τ-y)):=by omega
 have V:0<=(t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <=-((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have W:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have F:0 <= -τ \/ 0 <=-t-1\/0<=1-a-ρ-6*τ \/ 0 <=-(4*a+3*y+4*ρ+1)-1\/0 <=-(t+4*τ-y)-1\/0 <=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have wa:0<=1-τ \/ 0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0 <= -ρ-1\/0 <=-y-1\/0<=y-2:=by have q0:=b.bag c;clear*-q0;by_contra! wf;apply q0<;>omega
 have wb:0<=(Ce 2 τ):=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have l:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 u
 have n:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have o:0<=τ:=by exact s.ht
 have p:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven oT;unfold zz at e;clear*-e;omega
 have q:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have h:0<=3-τ \/ 0<=τ-5\/0<=(Ce 2 τ)-τ:=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have k:0<=7-τ \/ 0<=τ-9\/0<=(Ce 2 τ)-τ:=by have r:=s.ht;clear*-r;unfold Ce BG;split_ifs<;>omega
 have wd:0<=τ:=by exact s.ht
 have wc:τ=2*(τ/2):=Q0 u
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-u gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=Q1
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold cuH
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-f0;omega
 ·clear*-f1;omega
 ·clear*-f2;omega
 ·clear*-f3;omega
 ·clear*-f4;omega
 ·clear*-f5;omega
 ·clear*-f6;omega
 ·clear*-f7;omega
 ·clear*-f8;omega
 ·clear*-f9;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-wa;omega
 ·clear*-wb;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-wd;omega
 ·clear*-wc;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
