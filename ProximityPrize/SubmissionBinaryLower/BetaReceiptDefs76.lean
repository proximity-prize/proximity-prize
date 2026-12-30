import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 12500000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN}{S:ubh D}{p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r}{g:Fld}
def ucQ76(h τ:ℤ):ℤ:=if τ%(2*h)=0/\0<=τ then τ else ucQ h τ
lemma uBlE76{D:ubN}{S:ubh D}{p q r:Fld[X]}
  {data:NativeFlatBetaData S p q r}(F:NativeRootLevel data)(s:Finset L) :
  8*(∑ x∈s,ucQ76 F.order (tauOrder data x)) <=
   8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
 have f (p:Fld[X])(pn:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have h:((F.d0.map jK)*(F.e0.map jK)).derivative=((F.d0*F.e0).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have b:=uAd5 (F.d0.map jK) (F.e0.map jK)
   (f _ F.d_nonzero) (f _ F.e_nonzero) (by rw[h];exact f _ F.derivative_nonzero) s
 rw[h,natDegree_map_eq_of_injective (jK).injective] at b;have d:(0:ℤ)<F.order:=by exact_mod_cast F.order_pos
 have bound (x:L)(_:x∈s) :
   ucQ76 F.order (tauOrder data x) <=
    (F.order:ℤ)*(((F.d0.map jK).rootMultiplicity x:ℤ)-((F.d0.map jK).rootMultiplicity x:ℤ)%2):=by
  rw[F.root_order]
  generalize (F.d0.map jK).rootMultiplicity x=n
  unfold ucQ76;split_ifs with parity
  .obtain ⟨c,hc⟩:=Int.dvd_of_emod_eq_zero parity.1
   have l:(n:ℤ)=2*c:=mul_left_cancel₀ d.ne' (by linarith only[hc])
   have k:(n:ℤ)%2=0:=by omega
   simp [k]
  unfold ucQ;split_ifs with e v
  . have en:(n:ℤ)=2:=mul_left_cancel₀ d.ne' (e.trans (mul_comm _ _))
    rw[en];norm_num
  . have en:(n:ℤ)=4:=by
     obtain ⟨h₂,h₈⟩:=v;rw[h₂] at h₈;omega
    rw[en,v.1];norm_num
  refine max_le (mul_nonneg d.le (by omega)) ?_
  rw[<- mul_sub_one];exact mul_le_mul_of_nonneg_left (by omega) d.le
 have a:=Finset.sum_le_sum bound;rw[<-Finset.mul_sum] at a;have u:=a.trans (mul_le_mul_of_nonneg_left b d.le);have c:=Nat.mul_le_mul_left (8*F.order) F.derivative_cap;have ha:8*F.order=2^(F.j+3):=by unfold NativeRootLevel.order;rw[pow_add];ring
 have w:8*F.order*(data.source.natDegree/2^(F.j+3))<=data.source.natDegree:=by
  rw[ha];exact Nat.mul_div_le _ _
 have e:data.e.natDegree=F.order*F.e0.natDegree:=by rw[F.denominator,natDegree_pow];rfl
 have g:8*F.order*(F.d0*F.e0).derivative.natDegree<=8*data.e.natDegree+data.source.natDegree:=by
  rw[Nat.mul_add] at c;rw[e,<- Nat.mul_assoc];exact c.trans (Nat.add_le_add_left w _)
 have i:8*(F.order:ℤ)*(F.d0*F.e0).derivative.natDegree<=8*(data.e.natDegree:ℤ)+(data.source.natDegree:ℤ):=by
  exact_mod_cast g
 linarith only[u,i]
def uik76(p:Mix)(r:Rate)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def uAC676(p:Mix)(r:Rate)(h:ℤ)(l j:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 Pole65 a ρ τ -> EarlyInfo68 j a ρ τ y t φ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (ucQ76 h τ) φ+r.node k+(r.i*i+r.m*m)
def boostedPaid76(r:Rate)(a loss W n0 n1 v den E i m:ℤ):Prop:=
 4*(a*262144+10000000+r.den*den)<=
  (16000000+loss)*W+(4*r.z+loss)*n0+(4*r.o+loss)*n1-
  4*r.v*v+4*r.i*i+4*r.m*m-4*r.e*E
end ProximityPrize.SubmissionBinaryLower.ufn.J60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
lemma bpT(a b:ℤ):a<b\/b<=a:=lt_or_ge a b
def bpHfour0(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-4*x4+τ/\0<=4*x4-τ))/\
 ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
 ((0<=t-2*x6/\0<=-t+2*x6))/\
 ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ))/\
 ((0<=a-x1-2*x9/\0<=-a+x1+2*x9))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x9/\0<=-a+2*x9+1))
lemma bpFfour0{l:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)(ah:3<=l/\l<=4) :
  bpHfour0 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (ucQ76 4 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ai:=s.intt;have mh:=s.low (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have f:=s.fl ah.2;have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have ag:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have e (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at e;have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ai;omega
 have f7:0<=a:=by clear*-ha;omega
 have f9:0<=i:=by clear*-hn;omega
 have g:0<=m:=by clear*-mn;omega
 have j:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-c;omega
 have k:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have n:0<=H+1:=by clear*-mh;omega
 have o:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have p:0<=(ucQ76 4 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=(ucQ76 4 τ)-τ+4:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=7-τ\/0<= τ-9\/0<=(ucQ76 4 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have v:0<=y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have w:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-b;split_ifs at b <;> omega
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-e;omega
 have aa:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have ab:0<= τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=by clear*-c;omega
 have ac:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;omega
 have ad:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-sz;omega
 have ae:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-ag;omega
 have g2:(a%2)=a-2*(a/2):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have af:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHfour0;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-g;omega
 .clear*-j;omega
 .clear*-k;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-af;omega
def bpHfour1(H a i m t x0 x1 x10 x11 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x1+2*x2/\0<=a-x1-2*x2))/\
 ((0<=x1/\0<=-x1+1))/\
 ((0<=a-x1))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x3+τ/\0<=2*x3-τ))/\
 ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=xC))/\
 ((0<=xC-τ+4))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
 ((0<=-a+1)\/(0<=-H)\/(0<=-τ+3)\/(0<=i-1))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<= τ-1))/\
 ((0<=-4*x5+τ/\0<=4*x5-τ))/\
 ((0<=a-2*x6+y+ρ-2*τ/\0<=-a+2*x6-y-ρ+2*τ))/\
 ((0<=t-2*x7/\0<=-t+2*x7))/\
 ((0<=a+t-4*x8+y+ρ-2*τ/\0<=-a-t+4*x8-y-ρ+2*τ))/\
 ((0<=-a-t+2*x9-y-ρ+2*τ/\0<=a+t-2*x9+y+ρ-2*τ))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=-τ+7)\/(0<=t+x9)\/(0<=t-4*x10+x9/\0<=-t+4*x10-x9))/\
 ((0<= τ-5)\/(0<=-τ+3)\/(0<=a-4)\/(0<=-a+2)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=H-5)\/(0<=-H+3)\/(0<=m-1))/\
 ((0<=xC))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=4*x5-τ/\0<=-4*x5+τ))/\
 ((0<=8*x11-xC/\0<=-8*x11+xC))/\
 ((0<=a-x1-2*x2/\0<=-a+x1+2*x2))/\
 ((0<=a-2*x2/\0<=-a+2*x2+1))/\
 ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
 ((0<=a-2*x6+y+ρ-2*τ/\0<=-a+2*x6-y-ρ+2*τ+1))/\
 ((0<=t-4*x10+x9/\0<=-t+4*x10-x9+3))
lemma bpFfour1{l:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)(b:3<=l/\l<=4) :
  bpHfour1 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) ((t+(a+y+ρ-2*τ+t)/2)/4) (τ/8) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ+t)/2) (ucQ76 4 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aq:=s.intt;have mh:=s.low (by decide)
 have e:=s.node (by decide)
 have pay:=s.one rfl;obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have f:=s.fl b.2;have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have g:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hit (h₀:τ=4)(h₁:a=3)(h₂:ρ=0)(h₃:H=4):1<=m:=s.hit rfl h₀ h₁ h₂ h₃ b.1 b.2
 have hard (h₀:8<= τ)(h₁:8*a+20*ρ-8*τ= -8)(h₂:t+((a+y+ρ-2*τ+t)/2)<0):
   (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard b.2 h₀ (.inl ⟨rfl,h₁⟩)).odd b.1 h₂
 have j (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at j;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aq;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have n:0<=m:=by clear*-mn;omega
 have p:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-c;omega
 have q:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have r:0<=H+1:=by clear*-mh;omega
 have v:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have w:0<=(ucQ76 4 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have x:0<=(ucQ76 4 τ)-τ+4:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=7-τ\/0<= τ-9\/0<=(ucQ76 4 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=y/\0<=1-y:=by clear*-e;split_ifs at e <;> omega
 have ab:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-e;split_ifs at e <;> omega
 have ac:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-j;omega
 have ad:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have ae:0<=1-a\/0<=-H\/0<=3-τ\/0<=i-1:=by clear*-pay;omega
 have af:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have ag:0<= τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=by clear*-c;omega
 have ah:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;omega
 have ai:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-sz;omega
 have aj:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-g;omega
 have ak:0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t/\0<=-(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t):=by clear*-g;omega
 have al:0<=(8*a+20*ρ-8*τ)+7\/0<=7-τ\/0<=t+((a+y+ρ-2*τ+t)/2)\/0<=t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2):=by clear*-hard d;omega
 have am:0<= τ-(5)\/0<=(3)-τ\/0<=a-(4)\/0<=(2)-a\/0<= ρ-(1)\/0<=(-1)-ρ\/0<=H-(5)\/0<=(3)-H\/0<=m-1:=by clear*-hit;omega
 have an:0<=(ucQ76 4 τ):=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have ap : τ = 4*(τ/4):=by clear*-c;omega
 have gC:(ucQ76 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-c gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g2:(a%2)=a-2*(a/2):=by clear*-;omega
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g5:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g7:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have ao:0<=(t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0<=3-((t+(a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)):=by clear*-;omega
 unfold bpHfour1;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-n;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-k;omega
 .clear*-ap;omega
 .clear*-gC;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g5;omega
 .clear*-g7;omega
 .clear*-ao;omega
def bpHfour2(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xA xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
 ((0<=-xA+1))/\
 ((0<=-4*x4+τ/\0<=4*x4-τ))/\
 ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
 ((0<=t-2*x6/\0<=-t+2*x6))/\
 ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<= τ))/\
 ((0<=4*x4-τ/\0<=-4*x4+τ))/\
 ((0<=a-x1-2*x9/\0<=-a+x1+2*x9))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=t-2*x6/\0<=-t+2*x6+1))/\
 ((0<=a-2*x9/\0<=-a+2*x9+1))
lemma bpFfour2{l:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)(aj:3<=l/\l<=4) :
  bpHfour2 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (ucQ76 4 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ak:=s.intt;have mh:=s.mid (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have f:=s.fl aj.2;have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have ai:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hp:=s.umi;have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ak;omega
 have f7:0<=a:=by clear*-ha;omega
 have f9:0<=i:=by clear*-hn;omega
 have h:0<=m:=by clear*-mn;omega
 have j:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-c;omega
 have k:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have n:0<=H:=by clear*-mh;omega
 have o:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have p:0<=(ucQ76 4 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=(ucQ76 4 τ)-τ+4:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=7-τ\/0<= τ-9\/0<=(ucQ76 4 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have v:0<=y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have w:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-b;split_ifs at b <;> omega
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have z:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have aa:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ab:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ac:0<= τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=by clear*-c;omega
 have ad:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;omega
 have ae:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-sz;omega
 have af:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-ai;omega
 have e:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have g:0<= τ:=by exact s.ht
 have ah : τ = 4*(τ/4):=by clear*-c;omega
 have g2:(a%2)=a-2*(a/2):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have ag:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHfour2;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-h;omega
 .clear*-j;omega
 .clear*-k;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-e;omega
 .clear*-g;omega
 .clear*-ah;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g7;omega
 .clear*-ag;omega
def bpHfour3(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-x0/\0<=x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=xC))/\
 ((0<=xC-τ+4))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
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
lemma bpFfour3{l:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 l a H ρ τ y t φ i m)(c:(4:ℤ)∣τ)(ac:3<=l/\l<=4) :
  bpHfour3 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (τ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (a/2) (ucQ76 4 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ad:=s.intt;have mh:=s.mid (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have f:=s.fl ac.2;have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have e:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ad;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have h:0<=m:=by clear*-mn;omega
 have j:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-c;omega
 have k:0<=H:=by clear*-mh;omega
 have n:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have o:0<=(ucQ76 4 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=(ucQ76 4 τ)-τ+4:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=7-τ\/0<= τ-9\/0<=(ucQ76 4 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have v:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-b;split_ifs at b <;> omega
 have w:0<=a-1/\0<=-(a-1):=by clear*-sim;omega
 have x:0<= τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=by clear*-c;omega
 have z:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;omega
 have aa:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-sz;omega
 have ab:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-e;omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have gC:(ucQ76 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-c gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:((a+y+ρ-2*τ+t)%4)=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4):=by clear*-;omega
 have g2:(a%2)=a-2*(a/2):=by clear*-;omega
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHfour3;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-e;omega
 .clear*-f6;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-h;omega
 .clear*-j;omega
 .clear*-k;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-g;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g6;omega
 .clear*-g9;omega
def bpHfour4(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x1+2*x2/\0<=a-x1-2*x2))/\
 ((0<=x1/\0<=-x1+1))/\
 ((0<=a-x1))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x3+τ/\0<=2*x3-τ))/\
 ((0<=-2*x4+ρ/\0<=2*x4-ρ+1))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=xC-τ+4))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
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
lemma bpFfour4{l:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 l a H ρ τ y t φ i m)(b:(4:ℤ)∣τ)(af:3<=l/\l<=4) :
  bpHfour4 H a i m t ((a+y+ρ-2*τ+t)%4) (a%2) (a/2) (τ/2) (ρ/2) (τ/4) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/4) (τ/8) (ucQ76 4 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ag:=s.intt;have mh:=s.mid (by decide)
 have c:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f:=s.fl af.2;have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have ae:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ag;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have g:0<=m:=by clear*-mn;omega
 have h:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-b;omega
 have j:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have k:0<=H:=by clear*-mh;omega
 have n:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have o:0<=(ucQ76 4 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=(ucQ76 4 τ)-τ+4:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=7-τ\/0<= τ-9\/0<=(ucQ76 4 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have v:0<=-τ\/0<=-y:=by clear*-yu;omega
 have w:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-c;omega
 have x:0<= τ-4*(τ/4)/\0<=-(τ-4*(τ/4)):=by clear*-b;omega
 have z:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;omega
 have aa:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-sz;omega
 have ab:0<=(a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0<=-((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-ae;omega
 have e:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have ad : τ = 4*(τ/4):=by clear*-b;omega
 have gC:(ucQ76 4 τ)=8*(τ/8):=by have gq:=s.ht;clear*-b gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g2:(a%2)=a-2*(a/2):=by clear*-;omega
 have g3:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g8:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have ac:0<= τ-8*(τ/8)/\0<=7-(τ-8*(τ/8)):=by clear*-;omega
 unfold bpHfour4;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-g;omega
 .clear*-h;omega
 .clear*-j;omega
 .clear*-k;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-e;omega
 .clear*-ad;omega
 .clear*-gC;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g8;omega
 .clear*-ac;omega
def bpHzero0(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
 ((0<=a-2*x3+y+ρ-2*τ+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<= τ))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
 ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
 ((0<=a-2*x5/\0<=-a+2*x5+1))
lemma bpFzero0{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=0):
  bpHzero0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ai:=s.intt;have mh:=s.low (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp;have g:=b.floor.first e;unfold zz at g;have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<=a-(a%2):=by clear*-ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ai;omega
 have f7: 0<=a:=by clear*-ha;omega
 have f9: 0<=i:=by clear*-hn;omega
 have n: 0<=m:=by clear*-mn;omega
 have o: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have p: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have q: 0<=H+1:=by clear*-mh;omega
 have r: 0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have v: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have w: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have x: 0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have aa: 0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have ab: 0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have ac: 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ad: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have ae: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-g;omega
 have af: 0<=φ+1:=by clear*-g;omega
 have ag: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).parity.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at c;omega
 have ah: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at c;omega
 have l: 0<=τ:=by exact s.ht
 have k: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g3:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHzero0;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-l;omega
 .clear*-k;omega
 .clear*-g1;omega
 .clear*-g3;omega
 .clear*-g6;omega
def bpHzero1(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<= τ-1))/\
 ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=a-2*x4+y+ρ-2*τ+φ))/\
 ((0<= φ+1))/\
 ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
 ((0<=t+x6-2*x7/\0<=-t-x6+2*x7+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=4*x8-xC/\0<=-4*x8+xC))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=-4*x8+τ/\0<=4*x8-τ+3))
lemma bpFzero1{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(k:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(e:j=0):
  bpHzero1 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aw:=s.intt;have mh:=s.low (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have g:=c.floor.first e;unfold zz at g;have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<=a-(a%2):=by clear*-ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aw;omega
 have f7: 0<=a:=by clear*-ha;omega
 have f8: 0<=τ:=by clear*-ht;omega
 have f9: 0<=i:=by clear*-hn;omega
 have q: 0<=m:=by clear*-mn;omega
 have r: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-k;omega
 have v: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w: 0<=H+1:=by clear*-mh;omega
 have x: 0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have z: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ac: 0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have ad: 0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have ae: 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-l;omega
 have af: 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have ag: 0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have ah: 0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have ai: 0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have aj: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have ak: 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have al: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-g;omega
 have am: 0<=φ+1:=by clear*-g;omega
 have an: 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have ao: 0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have ap: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).parity.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at b;omega
 have aq: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at b;omega
 have ar: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at b;omega
 have au: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at b;omega
 have p: 0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n: 0<=7-τ\/0<=τ-9\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have av : τ = 2*(τ/2):=by clear*-k;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-k gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g3:0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g9:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bpHzero1;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-ap;omega
 .clear*-aq;omega
 .clear*-ar;omega
 .clear*-au;omega
 .clear*-p;omega
 .clear*-n;omega
 .clear*-av;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g4;omega
 .clear*-g9;omega
def bpHzero2(H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
 ((0<=-xA+1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
 ((0<=a-2*x3+y+ρ-2*τ+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))
lemma bpFzero2{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(h:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(e:j=0):
  bpHzero2 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ak:=s.intt;have mh:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have g:=c.floor.first e;unfold zz at g;have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<=a-(a%2):=by clear*-ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ak;omega
 have f7: 0<=a:=by clear*-ha;omega
 have f8: 0<=τ:=by clear*-ht;omega
 have f9: 0<=i:=by clear*-hn;omega
 have n: 0<=m:=by clear*-mn;omega
 have o: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-h;omega
 have p: 0<=H:=by clear*-mh;omega
 have q: 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have r: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have v: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have w: 0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have x: 0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have z: 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have aa: 0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have ab: 0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ac: 0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ad: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have ae: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-g;omega
 have af: 0<=φ+1:=by clear*-g;omega
 have ag: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).parity.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at b;omega
 have ah: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at b;omega
 have ai: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-c e ha;by_cases b:uiu a ρ τ y t
  .have law:=(c.law b).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at b;omega
 have l: 0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have k: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have aj : τ = 2*(τ/2):=by clear*-h;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHzero2;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-l;omega
 .clear*-k;omega
 .clear*-aj;omega
 .clear*-g1;omega
 .clear*-g2;omega
def bpHzero3(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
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
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ+φ)\/(0<=a+4*y+4*ρ-8*τ+4*φ+4)\/(0<=y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<=a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<= τ))/\
 ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
 ((0<=a-2*x4/\0<=-a+2*x4+1))
lemma bpFzero3{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=0):
  bpHzero3 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have x:=s.intt;have mh:=s.mid (by decide)
 have g:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have e:=b.floor.first c;unfold zz at e;have z: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-x;omega
 have f9: 0<=i:=by clear*-hn;omega
 have k: 0<=m:=by clear*-mn;omega
 have l: 0<=H:=by clear*-mh;omega
 have n: 0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have o: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q: 0<=y/\0<=1-y:=by clear*-g;split_ifs at g <;> omega
 have r: 0<=a-1/\0<=-(a-1):=by clear*-sim;omega
 have v: 0<=φ+1:=by clear*-e;omega
 have w: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).first c
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at f;omega
 have h: 0<=τ:=by exact s.ht
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHzero3;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-z;omega
 .clear*-f6;omega
 .clear*-f9;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-h;omega
 .clear*-g1;omega
 .clear*-g5;omega
def bpHzero4(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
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
 ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=a+y+ρ-2*τ+φ+1)\/(0<=a-t+y+ρ-2*τ+2*φ+2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
lemma bpFzero4{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(h:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=0):
  bpHzero4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have al:=s.intt;have mh:=s.mid (by decide)
 have k:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f:=b.floor.first e;unfold zz at f;have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<=a-(a%2):=by clear*-ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-al;omega
 have f7: 0<=a:=by clear*-ha;omega
 have f8: 0<=τ:=by clear*-ht;omega
 have f9: 0<=i:=by clear*-hn;omega
 have q: 0<=m:=by clear*-mn;omega
 have r: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-h;omega
 have v: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w: 0<=H:=by clear*-mh;omega
 have x: 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have z: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab: 0<=y/\0<=1-y:=by clear*-yl yh;omega
 have ac: 0<=-τ\/0<=-y:=by clear*-yu;omega
 have ad: 0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have p:=s.ht;clear*-d e0 p;omega
 have ae: 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-k;omega
 have af: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have ag: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear*-f;omega
 have ah: 0<=φ+1:=by clear*-f;omega
 have ai: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).parity.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at c;omega
 have aj: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).first e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at c;omega
 have o: 0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have l: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have g:=s.ht;clear*-g;unfold ucQ76 ucQ;split_ifs <;> omega
 have n: 0<=7-τ\/0<=τ-9\/0<=(ucQ76 2 τ)-τ:=by have g:=s.ht;clear*-g;unfold ucQ76 ucQ;split_ifs <;> omega
 have ak : τ = 2*(τ/2):=by clear*-h;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g3:0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 unfold bpHzero4;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-o;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-ak;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g4;omega
def bpHj10(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=t-2*x2/\0<=-t+2*x2+1))/\
 ((0<=t-2*x2+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))
lemma bpFj10{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bpHj10 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aj:=s.intt;have mh:=s.low (by decide)
 have c:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have f:=b.floor.second e;have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aj;omega
 have f7:0<=a:=by clear*-ha;omega
 have f9:0<=i:=by clear*-hn;omega
 have q:0<=m:=by clear*-mn;omega
 have r:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have v:0<=H+1:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have x:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab:0<=y/\0<=1-y:=by clear*-c;split_ifs at c <;> omega
 have ac:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-c;split_ifs at c <;> omega
 have ad:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have ae:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have af:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ag:0<= φ+t-2*(t/2):=by clear*-f;omega
 have ah:0<= φ+1:=by clear*-f;omega
 have ai:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases k:uiu a ρ τ y t
  .have law:=(b.law k).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at k;omega
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have l:=b.floor.firstEven (by omega);unfold zz at l;clear*-l;omega
 have p:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have g (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at g;clear*-g;omega
 have n:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 unfold bpHj10;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-n;omega
def bpHj11(H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<= τ-1))/\
 ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=4*x6-xC/\0<=-4*x6+xC))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))
lemma bpFj11{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(f:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bpHj11 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ao:=s.intt;have mh:=s.low (by decide)
 have c:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have g:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ao;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have q:0<=m:=by clear*-mn;omega
 have r:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-f;omega
 have v:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w:0<=H+1:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have z:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab:0<=y/\0<=1-y:=by clear*-c;split_ifs at c <;> omega
 have ac:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-c;split_ifs at c <;> omega
 have ad:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-l;omega
 have ae:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have af:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have ag:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have ah:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have ai:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have aj:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ak:0<= φ+t-2*(t/2):=by clear*-g;omega
 have al:0<= φ+1:=by clear*-g;omega
 have am:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases k:uiu a ρ τ y t
  .have law:=(b.law k).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at k;omega
 have p:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have an : τ = 2*(τ/2):=by clear*-f;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-f gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 unfold bpHj11;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-p;omega
 .clear*-n;omega
 .clear*-an;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g5;omega
 .clear*-g6;omega
def bpHj12(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
 ((0<=-xA+1))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=-τ)\/(0<=H-a-1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=t-2*x4/\0<=-t+2*x4+1))/\
 ((0<=t-2*x4+φ))/\
 ((0<= φ+1))/\
 ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
 ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=t-2*x4/\0<=-t+2*x4+1))/\
 ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))
lemma bpFj12{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bpHj12 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have al:=s.intt;have mh:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have g:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-al;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have l:0<=m:=by clear*-mn;omega
 have n:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have o:0<=H:=by clear*-mh;omega
 have p:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have q:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have v:0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have w:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have z:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have aa:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ab:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ac:0<=(8*a+20*ρ-8*τ)-1\/0<=-τ\/0<=H-a-1:=by clear*-pos d;omega
 have ad:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ae:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have af:0<= φ+t-2*(t/2):=by clear*-g;omega
 have ag:0<= φ+1:=by clear*-g;omega
 have ah:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have ai:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have aj:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at c;omega
 have ak:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at c;omega
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have h:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=by clear*-;omega
 unfold bpHj12;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-k;omega
 .clear*-h;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g5;omega
 .clear*-g7;omega
def bpHj13(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=a-1/\0<=-a+1))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<= τ))/\
 ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
 ((0<=a-2*x4/\0<=-a+2*x4+1))
lemma bpFj13{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
  bpHj13 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have x:=s.intt;have mh:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have g:=b.floor.second c;have z:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-x;omega
 have f9:0<=i:=by clear*-hn;omega
 have k:0<=m:=by clear*-mn;omega
 have l:0<=H:=by clear*-mh;omega
 have n:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have o:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have r:0<=a-1/\0<=-(a-1):=by clear*-sim;omega
 have v:0<= φ+1:=by clear*-g;omega
 have w:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  .have law:=(b.law e).second c
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at e;omega
 have h:0<= τ:=by exact s.ht
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHj13;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-z;omega
 .clear*-f9;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-h;omega
 .clear*-g1;omega
 .clear*-g5;omega
def bpHj14(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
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
 ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<= φ+1))/\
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
lemma bpFj14{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(f:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bpHj14 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have an:=s.intt;have mh:=s.mid (by decide)
 have k:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have g:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-an;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have p:0<=m:=by clear*-mn;omega
 have q:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-f;omega
 have r:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have v:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have x:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have ab:0<=-τ\/0<=-y:=by clear*-yu;omega
 have ac:0<=(8*a+20*ρ-8*τ)-a+3*y\/0<=(8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have ad:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have ae:0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have o:=s.ht;clear*-d e0 o;omega
 have af:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-k;omega
 have ag:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ah:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ai:0<= φ+t-2*(t/2):=by clear*-g;omega
 have aj:0<= φ+1:=by clear*-g;omega
 have ak:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have al:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases h:uiu a ρ τ y t
  .have law:=(b.law h).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at h;omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have c:=s.intt;clear*-c;omega
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have c:=b.floor.firstEven (by omega);unfold zz at c;clear*-c;omega
 have am : τ = 2*(τ/2):=by clear*-f;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-f gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g8:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bpHj14;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-am;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g5;omega
 .clear*-g6;omega
 .clear*-g8;omega
def bpHdeep0(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=a+t-2*x3+y+ρ-2*τ/\0<=-a-t+2*x3-y-ρ+2*τ+1))/\
 ((0<=x3-2*x4/\0<=-x3+2*x4+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x3)\/(0<=-x3+2*x4))/\
 ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<= τ))/\
 ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
 ((0<=t-2*x6/\0<=-t+2*x6))/\
 ((0<=2*x1-τ/\0<=-2*x1+τ))/\
 ((0<=4*x7-xC/\0<=-4*x7+xC))/\
 ((0<=a-x0-2*x8/\0<=-a+x0+2*x8))/\
 ((0<=a+t-4*x4+y+ρ-2*τ/\0<=-a-t+4*x4-y-ρ+2*τ+3))/\
 ((0<=t-2*x6/\0<=-t+2*x6+1))/\
 ((0<=-4*x7+τ/\0<=4*x7-τ+3))/\
 ((0<=a-2*x8/\0<=-a+2*x8+1))
lemma bpFdeep0{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(k:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:2<=j) :
  bpHdeep0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have aq:=s.intt;have mh:=s.low (by decide)
 have g:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aq;omega
 have f7:0<=a:=by clear*-ha;omega
 have f9:0<=i:=by clear*-hn;omega
 have v:0<=m:=by clear*-mn;omega
 have w:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-k;omega
 have x:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have aa:0<=H+1:=by clear*-mh;omega
 have ab:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have ac:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ad:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ae:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have af:0<=y/\0<=1-y:=by clear*-g;split_ifs at g <;> omega
 have ag:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-g;split_ifs at g <;> omega
 have ah:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-l;omega
 have ai:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have aj:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ak:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have al:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have am:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have an:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).shifted e |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have ao:0<=1-τ\/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have n:=b.jet74 e;clear*-n;by_contra! bad;apply n <;> omega
 have o:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have c:=s.intt;clear*-c;omega
 have p:0<= τ:=by exact s.ht
 have q:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have c:=b.floor.firstEven (by omega);unfold zz at c;clear*-c;omega
 have r:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have c:=b.floor.secondEven e;clear*-c;omega
 have ap : τ = 2*(τ/2):=by clear*-k;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-k gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g5:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear*-;omega
 have g7:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g8:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 have g9:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHdeep0;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-ap;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g5;omega
 .clear*-g7;omega
 .clear*-g8;omega
 .clear*-g9;omega
def bpHdeep1(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<= τ-1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=t-2*x4/\0<=-t+2*x4))/\
 ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
 ((0<=x5-2*x6/\0<=-x5+2*x6+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x5)\/(0<=-x5+2*x6))/\
 ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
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
lemma bpFdeep1{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:2<=j) :
  bpHdeep1 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aq:=s.intt;have mh:=s.low (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have te:=b.floor.secondEven c;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aq;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have r:0<=m:=by clear*-mn;omega
 have v:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have w:0<=H+1:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have z:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ac:0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ad:0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have ae:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have af:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-l;omega
 have ag:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have ah:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have ai:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have aj:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ak:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have al:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have am:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  .have law:=(b.law e).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at e;omega
 have an:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  .have law:=(b.law e).shifted c |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at e;omega
 have ao:0<=1-τ\/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have n:=b.jet74 c;clear*-n;by_contra! bad;apply n <;> omega
 have p:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have k:=s.intt;clear*-k;omega
 have q:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have k:=b.floor.secondEven c;clear*-k;omega
 have ap : τ = 2*(τ/2):=by clear*-g;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g3:0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear*-;omega
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g7:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear*-;omega
 have g8:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bpHdeep1;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-ap;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g4;omega
 .clear*-g7;omega
 .clear*-g8;omega
def bpHdeep2(H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ):Prop:=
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
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
 ((0<=-xA+1))/\
 ((0<=t-2*x2/\0<=-t+2*x2))/\
 ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-2*x3+τ/\0<=2*x3-τ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<= τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x2/\0<=-t+2*x2))/\
 ((0<=2*x3-τ/\0<=-2*x3+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+τ/\0<=2*x3-τ+1))
lemma bpFdeep2{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(f:2<=j) :
  bpHdeep2 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have aj:=s.intt;have mh:=s.mid (by decide)
 have e:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have te:=c.floor.secondEven f;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aj;omega
 have f7:0<=a:=by clear*-ha;omega
 have f9:0<=i:=by clear*-hn;omega
 have q:0<=m:=by clear*-mn;omega
 have r:0<=H:=by clear*-mh;omega
 have v:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have w:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have x:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=y/\0<=1-y:=by clear*-e;split_ifs at e <;> omega
 have ab:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-e;split_ifs at e <;> omega
 have ac:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have ad:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have ae:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have af:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ag:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ah:0<=1-τ\/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have h:=c.jet74 f;clear*-h;by_contra! bad;apply h <;> omega
 have k:0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-g;omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have b:=s.intt;clear*-b;omega
 have n:0<= τ:=by exact s.ht
 have o:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have b:=c.floor.firstEven (by omega);unfold zz at b;clear*-b;omega
 have p:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have b:=c.floor.secondEven f;clear*-b;omega
 have ai : τ = 2*(τ/2):=by clear*-g;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear*-;omega
 unfold bpHdeep2;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-ai;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
def bpHdeep3(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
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
lemma bpFdeep3{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(b:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(x:2<=j) :
  bpHdeep3 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have z:=s.intt;have mh:=s.mid (by decide)
 have e:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have te:=c.floor.secondEven x;have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-z;omega
 have f9:0<=i:=by clear*-hn;omega
 have h:0<=m:=by clear*-mn;omega
 have k:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-b;omega
 have l:0<=H:=by clear*-mh;omega
 have n:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have o:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q:0<=y/\0<=1-y:=by clear*-e;split_ifs at e <;> omega
 have r:0<=a-1/\0<=-(a-1):=by clear*-sim;omega
 have v:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have g:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have f:=c.floor.firstEven (by omega);unfold zz at f;clear*-f;omega
 have w : τ = 2*(τ/2):=by clear*-b;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-b gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bpHdeep3;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f6;omega
 .clear*-f9;omega
 .clear*-h;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-g;omega
 .clear*-w;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g6;omega
def bpHdeep4(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=-τ+7)\/(0<= τ-9)\/(0<=xC-τ))/\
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
 ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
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
lemma bpFdeep4{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:2<=j) :
  bpHdeep4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ao:=s.intt;have mh:=s.mid (by decide)
 have k:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have te:=b.floor.secondEven c;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ao;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have p:0<=m:=by clear*-mn;omega
 have q:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have r:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have v:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have x:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab:0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ac:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have ad:0<=-τ\/0<=-y:=by clear*-yu;omega
 have ae:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have af:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-k;omega
 have ag:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ah:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ai:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have aj:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have ak:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have al:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).shifted c |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have am:0<=1-τ\/0<= τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have h:=b.jet74 c;clear*-h;by_contra! bad;apply h <;> omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have o:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have an : τ = 2*(τ/2):=by clear*-g;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear*-;omega
 have g9:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bpHdeep4;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-an;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g8;omega
 .clear*-g9;omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
