import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitAlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace jY
def ufo(t H:ℤ):Prop:=
 if t=0 then H=512\/1024<=H else if t= -512 then H=512 else if t= -1 then 32<=H else H=t
structure exM (t:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  Zero d H (K-r+w) z L xT yT->0<=P.afy K r w 0 e c L xT yT z v i b 0
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  0<=P.afy K r w G e c L xT yT z v i b e
end jY
end ProximityPrize.SubmissionBinaryLower.jZ
end UnitAlphaApply43
section UnitGroupOfG45512Two
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Gj.KO
def ubL:Spec:=⟨-12,0,0,-3,-4,-5,2,9,-12,-12,-9,-6,-3,0,-4,-12,-3,false,9,3⟩
variable {m b ν y z H G L h K r w a i:ℤ}
lemma u33(e:un2 m z b ν y)(f:min 0 b<=ν):
  un2 m z b (min 0 b) y:=by
 obtain⟨a,b0,c,d⟩:=e
 refine⟨a,b0,fun h=> ?_,fun h=>by have:=d h;omega⟩
 obtain⟨l,r,s,t,u,v,w,_⟩:=c h
 exact⟨l,r,s,t,u,v,w,by omega⟩
lemma uys(e:1<=m)(f:0<=b)(g:0<=ν)
  (p:un2 m z b ν y):Info ubL m b ν y z:=by
 obtain⟨_,_,simple,multi⟩:=p
 have a:2<=m -> -3+3*ν<=y:=by intro h;have:=multi h;omega
 have c:-12<=y:=by
  rcases eq_or_lt_of_le e with h|h
  ·have:=(simple h.symm).1;omega
  ·have:=a (by omega);omega
 constructor<;>(try simp only[ubL])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain⟨h0,h2,h3,h4,h5,h6,h7,hZ⟩:=simple h
  first | omega | (intro d;exact⟨h6 d,trivial⟩)
def aS9(H t L b a:ℤ):Prop:=
 (t=0/\0<=L/\0<=b/\0<=a)\/(4*t=H/\-4*H<=a) \/
 (4*t=2*H/\-8*H<=a)\/(3*H<=4*t/\-12*H<=a) \/
 (4*t<=-H/\3*(4*t)<=a)
lemma cfi(t:ℤ)(d:16<=H)(r:0<=z)(k:H∣z)(o:H*b=4*(z+t))
  (f:b%2=0->0<=L)(j:4∣b->0<=h)
  (p:un2 (0/H) (z/H) b (min 0 b) y):aS9 H t L (H*h) (H*y):=by
 obtain⟨s,rfl⟩:=k
 have q:0<=s:=by by_contra! h;nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have e:H*v=4*t:=by unfold v;linarith
 have a:(if v<=0 then 3*v else max (-4*v) (-12))<=y:=by
  by_cases h:s=0
  ·subst s;simpa [v] using (p.1 rfl rfl)
  have n:=p.2.1 rfl (by omega)
  unfold v
  split<;>omega
 rcases(show v=0\/v=1\/v=2\/3<=v\/v<=-1 by omega) with x|x|x|x|x
 ·have g:4∣b:=⟨s,by unfold v at x;omega⟩
  have l:=f (by unfold v at x;omega)
  have m:=j g
  have c:0<=y:=by rw[x] at a;norm_num at a;omega
  rw[x,mul_zero] at e
  exact .inl ⟨by omega,l,mul_nonneg (by omega) m,mul_nonneg (by omega) c⟩
 ·have c:-4<=y:=by rw[x] at a;norm_num at a;omega
  exact .inr (.inl ⟨by rw[x,mul_one] at e;omega,by nlinarith only[d,c]⟩)
 ·have c:-8<=y:=by rw[x] at a;norm_num at a;omega
  exact .inr (.inr (.inl ⟨by rw[x] at e;omega,by nlinarith only[d,c]⟩))
 ·have c:-12<=y:=by split at a<;>omega
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[d,e,x],by nlinarith only[d,c]⟩)))
 have c:3*v<=y:=by split at a<;>omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[d,e,x],by nlinarith only[d,c,e]⟩)))
def bt7(H t a:ℤ):Prop:=
 (4*t<=0/\-12*H+3*(4*t)<=a)\/(4*t=H/\-12*H<=a) \/
 (2*H<=4*t/\4*t<=4*H/\3*(4*t)-15*H<=a) \/
 (5*H<=4*t/\4*t<=6*H/\-4*H<=a)\/(7*H<=4*t/\-12*H<=a)
lemma cYY{t:ℤ}(a:16<=H)(c:H*b=4*t)
  (e:1<=m)(p:un2 m z b (min 0 b) y):bt7 H t (H*y):=by
 have h:-12+3*min 0 b<=y/\(2<=b->b<=4->3*b-15<=y)/\(5<=b->b<=6 -> -4<=y):=by
  rcases eq_or_lt_of_le e with h|h
  ·obtain⟨h0,h2,h3,h4,h5,h6,_,_⟩:=p.2.2.1 h.symm;omega
  have:=p.2.2.2 (by omega);omega
 rcases(show b<=0\/b=1\/(2<=b/\b<=4)\/(5<=b/\b<=6)\/7<=b by omega) with x|x|x|x|x
 ·have d:-12+3*b<=y:=by omega
  exact .inl ⟨by nlinarith only[c,a,x],by nlinarith only[a,d,c]⟩
 ·have d:-12<=y:=by omega
  exact .inr (.inl ⟨by rw[x,mul_one] at c;omega,by nlinarith only[a,d]⟩)
 ·have d:=h.2.1 x.1 x.2
  exact .inr (.inr (.inl ⟨by nlinarith only[a,c,x.1],by nlinarith only[a,c,x.2],
   by nlinarith only[a,d,c]⟩))
 ·have d:=h.2.2 x.1 x.2
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[a,c,x.1],by nlinarith only[a,c,x.2],
   by nlinarith only[a,d]⟩)))
 have d:-12<=y:=by omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[a,c,x],by nlinarith only[a,d]⟩)))
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma upj{H b t:ℤ}(a:16<=H)(d:H*b=4*t)
  (e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 ·left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl{a:oY}{n:TerminalPointNumbers}
  (b:aaH a n)(e:n.secondNumerator=0)(r:n.finalSource=1):
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 b e
 have p:=b.first_numerator_nonneg
 have q:=b.cross_polynomial_nonneg
 have u:=b.wronskian
 have l:=b.D_eq
 have o:=b.second_factor
 have m:=b.umD
 have s:a.qW=0:=by
  have f:a.qW=0\/a.qW=1:=by cases a<;>decide
  rcases f with h|h
  ·exact h
  exact(by have:=src h;omega)
 have d:=b.amv
 have t:=b.Di
 have c:=b.aJQ
 have g:=b.middle_plane
 have j:=b.middle_lower
 have k:=b.effective_pole_nonneg
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at g
 omega
namespace jY
structure exN (t:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  aS9 H (K-r+w) L xT yT->0<=P.afy K r w 0 e c L xT yT z v i b 0
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->(G=H\/2*H<=G)->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  bt7 H (K-r+w) yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  (G=H->7*H<=4*(K-r+w)->(4*(K-r+w)=7*H/\-8*H<=yT)\/8*H<=4*(K-r+w)) ->
  0<=P.afy K r w G e c L xT yT z v i b e
end jY
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
end UnitGroupOfG45512Two
section UnitPackOfFourthMoveCharge47
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure byW (d:ℤ)(kind:oY)(n:TerminalPointNumbers):Prop where
 low:kind.qW=0
 three:kind.RO=0
 middle:n.middle=n.leading+2*d
 det:n.determinant=2*n.leading+4*d
 wr:n.wronskianOrder=n.leading+d
 ab7:2*n.crossOrder=n.leading+d
 noG:n.secondNumerator=0
lemma byW.paid{d:ℤ}{h:oY}{n:TerminalPointNumbers}
  (raw:byW d h n)(g:aaH h n):
  n.determinantRoot-2*d=n.leading /\
  2*n.terminalDenominator+n.finalSource-d=n.leading /\
  n.secondNumerator-n.firstDirection+d=0/\n.finalSource=0:=by
 obtain⟨_,_,a,b,c,e,f⟩:=raw
 have p:=g.first_factor
 have q:=g.first_source_simple
 have r:=g.second_factor
 have s:=g.second_source_simple
 have t:=g.wronskian
 have u:=g.umD
 have v:=g.w_eq
 have w:=g.amv
 have x:=g.det_eq
 have j:=g.polar_eq
 have k:=g.polar_triangle
 have l:=g.root_triangle
 have m:=g.shift_triangle
 have o:=g.D_eq
 omega
end
section
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma up1{x:L}(a:ax8 D x .zero):TN D x=0:=by
 cases a with
 | zero i hx hi=>
  rw[TN,ite_eq_right]
  intro h
  obtain⟨j,b,h⟩:=Finset.mem_map.mp h
  have e:j=i:=BinaryIRSProfile.domain.injective
   ((jK).injective (h.trans hx))
  subst j
  have b:=(Finset.mem_filter.mp b).2
  omega
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure uuC (i a h u y g G e p m K w r:ℤ):Prop where
 low:i=0\/i=1
 alW:0<=a
 mid:-i<=h
 first:-i<=u
 org:y=0\/y=1
 src:e=0\/e=1
 num:0<=g
 poly:0<=p
 nonneg:0<=m
 factor:a+h=2*u+y
 pay:r=u+2*p
 agX:(r-e)%2=0
 wr:m<=2*(u+2*g)
 det:m<=2*K+2*i
 shift:2*w-r<=max 0 (2*m-(u+2*g))+2*i
 midpay:g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2<=(u-e)/2+2*p
 origin:i=1->y=(if 0< g then 1 else 0)
 zero:G=0->i=1->e=0
 pos:0< G->i=1->e=1
 ab7:0< G->(p< G->g=p)/\(G<=p->G<=g)
 triP:min K (u+g+p-w)<=a+2*G-2*w
 triK:min (a+2*G-2*w) (u+g+p-w)<=K
 triS:min K (a+2*G-2*w)<=u+g+p-w
namespace uuC
variable {i a h u y g G e p m K w r:ℤ}(s:uuC i a h u y g G e p m K w r)
include s
lemma basic(a:0<=G):0<=r/\-i<=K/\2*w-r-6*i<=4*K:=by
 have g:=s.low
 have j:=s.nonneg
 have d:=s.det
 have b:=s.shift
 have v:=s.wr
 have m:=s.pay
 have n:=s.num
 have first:=s.first
 have k:=s.poly
 have e:=s.src
 have c:=s.agX
 have f:0<=r:=by
  rcases eq_or_lt_of_le a with z|l
  ·have h:=s.zero z.symm
   omega
  by_cases h:p< G
  ·have:=(s.ab7 l).1 h
   omega
  omega
 omega
lemma aW6(z:G=0):
  w<=r+i/\(e=1->w< r)/\(w<0 -> -w<=K):=by
 subst z
 have b:=s.alW
 have f:=s.mid
 have n:=s.first
 have l:=s.poly
 have c:=s.num
 have a:=s.low
 have q:=s.org
 have g:=s.src
 have o:=s.origin
 have d:=s.zero rfl
 have v:=s.nonneg
 have h:=s.factor
 have p:=s.pay
 have m:=s.agX
 have mp:=s.midpay
 have k:=s.triK
 have x:=s.shift
 have wr:=s.wr
 have j:0<=u:=by
  clear*-b f n a q g o d h p m c
  rcases a with rfl|rfl
  ·omega
  ·have:=d rfl;have:=o rfl;split_ifs at *<;>omega
 refine⟨?_,?_,?_⟩
 ·clear*-b f n l c a q g o d v h p m mp x wr j
  rcases a with rfl|rfl
  ·rcases g with rfl|rfl<;>omega
  ·have:=d rfl;have:=o rfl;split_ifs at *<;>omega
 ·intro t
  clear*-b f n l c a q d v h p m mp x wr j t
  rcases a with rfl|rfl
  ·subst t;omega
  ·have:=d rfl;omega
 ·clear*-b l c j k
  omega
lemma bab(a:0< G)(b:G<=p):2*G-i<=r/\w<=r:=by
 have f:=s.basic a.le
 have e:=(s.ab7 a).2 b
 have g:=s.low
 have c:=s.factor
 have h:=s.mid
 have d:=s.first
 have k:=s.org
 have j:=s.pay
 have t:=s.triP
 omega
lemma bAx(a:0< G)(b:p< G)(e:K=r-w):3*w<=2*r+3*i:=by
 have c:=(s.ab7 a).1 b
 have h:=s.pay
 have g:=s.shift
 have det:=s.det
 have f:=s.nonneg
 have d:=s.low
 omega
lemma bQo(j:16<=G)(f:p< G)(t:a+2*G-w-r<=0)(rw:r< w):
  w=2*G+a-r/\w<=2*r+i/\5*w<=4*G+4*r-2*e+5*i+2:=by
 have n:=(s.ab7 (by omega)).1 f
 have A:=s.pay
 have x:=s.shift
 have wr:=s.wr
 have y:=s.triP
 have z:=s.triS
 have k:=s.alW
 have q:=s.low
 have l:=s.basic (by omega)
 have o:=s.mid
 have mp:=s.midpay
 have d:=s.agX
 have b:w=2*G+a-r:=by omega
 have v:w-i<=m:=by omega
 refine⟨b,by omega,?_⟩
 have c:4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)<=2*r-m+2:=by omega
 omega
end uuC
end
section
lemma jUV(d L i B a b u y o m K w e:ℤ)
  (g:0<=L)(n:L<=1)(f:0<=i)(c:i<=1)(q:0<=B)(A:B<=i)
  (l:4*d+L<=a)(j:2*d+L<=b+i)
  (s:a+b=2*u+y)(x:y<=1)(J:u<=o)(G:i=1->y=1->u+2<=o)
  (R:(u-3*d+L-e)%2=0)(O:0<=e)(r:e<=1)
  (t:2*d+L<=K+i)
  (Q:m+3*d+L+B<=2*K+2*i)
  (N:min (a-1+max L B) (o+(b+i+max L B)/2)<=2*K+2*i)
  (v:4*w<=e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))):
  B-3*i<=2*(K-2*d)-(w-d+L):=by
 have T:a+b+i<=2*o+1:=by clear*-s x J G f c;omega
 have M:a-4*d+2*L<=4*(K-2*d)+4*i+1:=by
  clear*-l j t N T g q c
  omega
 have P:B=1->K-2*d= -1->a-4*d+e<=1:=by
  intro z k
  have D:=min_le_iff.mp N
  have H:3*d-1<=u:=by clear*-l j s x g f c;omega
  have p:a>4*d->o<=3*d:=by clear*-D l j t z k g n f c q A;omega
  by_cases C:a>4*d
  ·have S:u=3*d:=by clear*-C H p J l j s x G z g n f c;omega
   clear*-C S l j s x G p J R z k g n f c O r;omega
  clear*-C r;omega
 obtain h|h:=le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B)
 ·rw[max_eq_left h] at v
  clear*-v M t c f q A r g n P
  omega
 rw[max_eq_right h] at v
 clear*-v M t Q j c f q A r g n
 omega
structure uuB (d:ℤ)(kind:oY)(n:TerminalPointNumbers)(B m:ℤ):Prop where
 low:kind.isNode=kind.qW
 three:kind.RO=0
 b0:0<=B
 bi:B<=kind.qW
 one:kind=.one->B=1
 pos:1<=d
 a:4*d+d%2<=n.leading
 b:2*d+d%2<=n.middle+kind.qW
 m0:0<=m
 wr:3*d+d%2<=n.wronskianOrder
 wrm:m+5*d+2*(d%2)<=2*n.wronskianOrder
 det:2*d+d%2<=n.determinantRoot+kind.qW
 detm:m+3*d+d%2+B<=2*n.determinantRoot+2*kind.qW
 deta:min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.qW+max (d%2) B)/2) <=
  2*n.determinantRoot+2*kind.qW
 slope:4*(n.secondNumerator-n.firstDirection)<=n.finalSource+
  max (n.leading+3*kind.qW-max (d%2) B)
   (max (4*m+3*kind.qW) (2*m+n.leading+2*kind.qW-n.middle))
 shift:n.shiftedLoss<=max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.qW
 middle:n.firstNumerator-kind.qW-n.firstDirection+
  min ((d+1)/2) ((n.middle+kind.qW+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
    <= n.crossOrder
namespace uuB
variable {kind:oY}{n:TerminalPointNumbers}{d B m:ℤ}
 (raw:uuB d kind n B m)(pr:aaH kind n)
include raw pr
lemma so(c:ℤ)(f:c<=kind.qW)(g:kind=.zero->c=0):
  4*kind.RO-3*kind.qW+c <=
  2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2):=by
 have bi:=raw.bi
 have b0:=raw.b0
 have j:=raw.one
 have o:c<=B:=by
  clear*-bi b0 j f g
  cases kind<;>simp[oY.qW] at *<;>omega
 have k:0<=kind.qW:=by cases kind<;>decide
 have l:kind.qW<=1:=by cases kind<;>decide
 have h:=pr.originY
 have low:=raw.low
 have r:=pr.wronskian
 have p:=pr.first_numerator_nonneg
 have q:=pr.second_factor
 have y:=pr.first_source_simple
 have e:=pr.second_source_simple
 have s:=jUV d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  k l b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
   intro one m
   have z:=h (by omega)
   split_ifs at z<;>omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
 rw[raw.three]
 omega
end uuB
end
namespace uuB
variable {kind:oY}{n:TerminalPointNumbers}{d B m:ℤ}
 (raw:uuB d kind n B m)(pr:aaH kind n)
include raw pr
lemma normalize:
  uuC kind.qW (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2):=by
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod pr
 have g:=pr.second_factor
 have e:=pr.first_source_simple
 have j:=pr.first_factor
 have a:=raw.a
 have b:=raw.b
 have low:=raw.low
 have v:=raw.three
 have f:=pr.wronskian
 refine⟨hi,by omega,by omega,by omega,e,pr.second_source_simple,pr.first_numerator_nonneg,
  pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
  fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
 ·have x:=raw.wr
  have y:=raw.wrm
  omega
 ·have x:=raw.det
  have y:=raw.detm
  have z:=raw.b0
  omega
 ·have x:=raw.shift
  have y:=pr.Di
  have z:=pr.amv
  omega
 ·have x:=raw.middle
  have y:=pr.umD
  clear*-x y f g
  omega
 ·intro z i
  have o:=pr.originY1 (low.trans i)
  simp[z] at o
  exact o
 ·intro c
  exact⟨fun h=>(ukb pr c h).1,fun h=>(unb pr c h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.amv
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle;clear*-x y z t;omega
  | have t:=pr.root_triangle;clear*-x y z t;omega
  | have t:=pr.shift_triangle;clear*-x y z t;omega
end uuB
end ProximityPrize.SubmissionBinaryLower.jZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
def uwW(db dt:ℤ)(a:oY)(n:TerminalPointNumbers):Prop:=
 (db=0/\dt=0)\/(dt=n.leading/\byW db a n) \/
  (db=0/\∃d B m:ℤ,dt=2*d/\uuB d a n B m)
def leY(data:A.OR B r)(jS a:K[X]):Prop:=
 ∀ (x:L)(m:ℤ)(kind:oY),ax8 D x kind ->
  aaH kind (data.Em x m) ->
  uwW (ord x (ext (ji jS))) (ord x (ext (ji a))) kind (data.Em x m)
