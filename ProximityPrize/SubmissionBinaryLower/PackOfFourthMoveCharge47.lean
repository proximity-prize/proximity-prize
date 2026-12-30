import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.TDich60
set_option Elab.async false
set_option linter.all false
section UnitAlphaApply43
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ubf
def ufo (t H:ℤ):Prop :=
 if t=0 then H=512\/1024<= H else if t= -512 then H=512 else if t= -1 then 32<= H else H=t
structure Valid43 (t:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  Zero d H (K-r+w) z L xT yT -> 0<= P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<= yT ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> 0<= P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
end ubf
end ProximityPrize.SubmissionBinaryLower.ube
end UnitAlphaApply43
section UnitGroupOfG45512Two
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def ubL:Spec:=⟨-12,0,0,-3,-4,-5,2,9,-12,-12,-9,-6,-3,0,-4,-12,-3,false,9,3⟩
variable {m b ν y z H G L h K r w a i:ℤ}
lemma u33 (e:un2 m z b ν y)(f:min 0 b<=ν) :
  un2 m z b (min 0 b) y:=by
 obtain ⟨a,b0,c,d⟩:=e;refine ⟨a,b0,fun h=>?_,fun h=>by have:=d h;omega⟩
 obtain ⟨l,r,s,t,u,v,w,_⟩:=c h;exact ⟨l,r,s,t,u,v,w,by omega⟩
lemma uys (d:1<= m)(f:0<= b)(g:0<=ν)(p:un2 m z b ν y):Info ubL m b ν y z:=by
 obtain ⟨_,_,simple,multi⟩:=p;have a:2<= m -> -3+3*ν<= y:=by intro h;have:=multi h;omega
 have e : -12<=y:=by
  rcases eq_or_lt_of_le d with h|h
  .have:=(simple h.symm).1;omega
  .have:=a (by omega);omega
 constructor<;>(try simp only[ubL])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h;obtain ⟨h0,h2,h3,h4,h5,h6,h7,hZ⟩:=simple h
  first | omega | (intro c;exact ⟨h6 c,trivial⟩)
def Zero45 (H t L b a:ℤ):Prop :=
 (t=0/\0<= L/\0<= b/\0<= a)\/(4*t=H /\ -4*H<= a) \/
 (4*t=2*H /\ -8*H<= a)\/(3*H<=4*t /\ -12*H<= a) \/
 (4*t<= -H/\3*(4*t)<= a)
lemma zero45 (t:ℤ)(c:16<= H)(n:0<= z)(i:H∣z)(l:H*b=4*(z+t))(e:b%2=0 -> 0<=L)(g:4∣b -> 0<= h)(p:un2 (0/H) (z/H) b (min 0 b) y):Zero45 H t L (H*h) (H*y):=by
 obtain ⟨s,rfl⟩:=i;have m:0<= s:=by by_contra! h;nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s;have d:H*v=4*t:=by unfold v;linarith
 have big:(if v<=0 then 3*v else max (-4*v) (-12))<=y:=by
  by_cases h:s=0
  .subst s;simpa [v] using (p.1 rfl rfl)
  have h1:=p.2.1 rfl (by omega)
  unfold v
  split<;>omega
 rcases (show v=0\/v=1\/v=2\/3<= v\/v<= -1 by omega) with x|x|x|x|x
 .have f:4∣b:=⟨s,by unfold v at x;omega⟩
  have j:=e (by unfold v at x;omega)
  have k:=g f;have a:0<= y:=by rw[x] at big;norm_num at big;omega
  rw[x,mul_zero] at d;exact .inl ⟨by omega,j,mul_nonneg (by omega) k,mul_nonneg (by omega) a⟩
 .have a : -4<= y:=by rw[x] at big;norm_num at big;omega
  exact .inr (.inl ⟨by rw[x,mul_one] at d;omega,by nlinarith only[c,a]⟩)
 .have a : -8<= y:=by rw[x] at big;norm_num at big;omega
  exact .inr (.inr (.inl ⟨by rw[x] at d;omega,by nlinarith only[c,a]⟩))
 .have a : -12<= y:=by split at big<;>omega
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[c,d,x],by nlinarith only[c,a]⟩)))
 have a:3*v<= y:=by split at big<;>omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[c,d,x],by nlinarith only[c,a,d]⟩)))
def Far45 (H t a:ℤ):Prop :=
 (4*t<=0 /\ -12*H+3*(4*t)<= a)\/(4*t=H /\ -12*H<= a) \/
 (2*H<=4*t/\4*t<=4*H/\3*(4*t)-15*H<= a) \/
 (5*H<=4*t/\4*t<=6*H /\ -4*H<= a)\/(7*H<=4*t /\ -12*H<= a)
lemma far45 {t:ℤ}(a:16<= H)(c:H*b=4*t)(e:1<= m)(p:un2 m z b (min 0 b) y):Far45 H t (H*y):=by
 have h : -12+3*min 0 b<= y/\(2<= b -> b<=4 -> 3*b-15<= y)/\(5<= b -> b<=6 -> -4<= y):=by
  rcases eq_or_lt_of_le e with h|h
  .obtain ⟨h0,h2,h3,h4,h5,h6,_,_⟩:=p.2.2.1 h.symm;omega
  have:=p.2.2.2 (by omega);omega
 rcases (show b<=0\/b=1\/(2<= b/\b<=4)\/(5<= b/\b<=6)\/7<= b by omega) with x|x|x|x|x
 .have d : -12+3*b<= y:=by omega
  exact .inl ⟨by nlinarith only[c,a,x],by nlinarith only[a,d,c]⟩
 .have d : -12<= y:=by omega
  exact .inr (.inl ⟨by rw[x,mul_one] at c;omega,by nlinarith only[a,d]⟩)
 .have d:=h.2.1 x.1 x.2
  exact .inr (.inr (.inl ⟨by nlinarith only[a,c,x.1],by nlinarith only[a,c,x.2],
   by nlinarith only[a,d,c]⟩))
 .have d:=h.2.2 x.1 x.2
  exact .inr (.inr (.inr (.inl ⟨by nlinarith only[a,c,x.1],by nlinarith only[a,c,x.2],
   by nlinarith only[a,d]⟩)))
 have d : -12<= y:=by omega
 exact .inr (.inr (.inr (.inr ⟨by nlinarith only[a,c,x],by nlinarith only[a,d]⟩)))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private lemma threeSource {a:TerminalSiteKind} {n:TerminalPointNumbers}(c:TerminalPointRows a n)(b:a.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply c.originY1
 cases a<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at b ⊢
private lemma upl {H G c:ℤ}(a:16<=H)(d:H∣G)(b:c=G-H*((G/H)%2))(e:4*H<=G):4*H <= c:=by
 obtain ⟨m,rfl⟩:=d;rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at b
 have g:4 <= m:=by by_contra! h;nlinarith only[h,e,a]
 have f:4 <= m-m%2:=by omega
 nlinarith only[f,a,b]
private lemma upj {H b t:ℤ}(a:16<=H)(d:H*b=4*t)(e:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases c:b<=14
 .left;nlinarith only[c,a,d]
 right
 nlinarith only[e,d,a,c]
private lemma uzl {b:TerminalSiteKind} {n:TerminalPointNumbers}(a:TerminalPointRows b n)(c:n.secondNumerator=0)(o:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 a c;have l:=a.first_numerator_nonneg;have m:=a.cross_polynomial_nonneg;have r:=a.wronskian;have i:=a.D_eq;have k:=a.second_factor;have j:=a.umD
 have p:b.lowAllowance=0:=by
  have d:b.lowAllowance=0\/b.lowAllowance=1:=by cases b<;>decide
  rcases d with h|h
  .exact h
  exact (by have:=src h;omega)
 have g:=a.phi_eq;have q:=a.loss;have f:=a.shift_cap;have e:=a.middle_plane;have low:=a.middle_lower;have en:=a.effective_pole_nonneg;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at e;omega
namespace ubf
structure Valid45 (t:ℤ)(d:Spec)(P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=0) -> 0<= z -> (t= -512 -> z=0) ->
  H%16=0 -> w<= r+i -> (e=1 -> w< r) -> (w<0 -> -w<= K) -> (v=1 -> e=0/\2<= r/\w<=0/\(w<0 -> 1-w<= K)) ->
  Zero45 H (K-r+w) L xT yT -> 0<= P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z -> 16∣H -> H<= G -> (G=H\/2*H<= G) -> w<= r ->
  (2*G-i<= r\/2*G+a<= w+r) ->
  (4*(K-r+w)<= H\/(4*(K-r+w)=2*H/\0<= L)\/3*H<=4*(K-r+w)) ->
  Far45 H (K-r+w) yT ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<= G/\2*G<=3*c)) ->
  K=r-w -> 3*w<=2*r+3*i-4*v -> (16∣H/\(v=1 -> 2<= r/\e=1)) -> 0<= L -> -H<= xT ->
  Near d G H a r w i L xT yT -> 0<= P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H -> 0<= b -> b <= i -> 4*v-3*i+b<=2*K-w -> (i=1 -> e=1) -> (v=1 -> e=1) -> 0<= z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<= G/\4*H<= c/\G-H<= c)) ->
  r< w -> w=2*G+a-r -> w<=2*r+i-4*v -> 5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<= G -> d.rest*H<= yT) ->
  (G=2*H -> 4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<= L)\/11*H<=4*(K-r+w)) ->
  (G=3*H -> (4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<= L /\ -H<= xT)\/17*H<=4*(K-r+w)) ->
  (G=H -> Main d H (K-r+w) L xT yT) ->
  (G=H -> 7*H<=4*(K-r+w) -> (4*(K-r+w)=7*H /\ -8*H<= yT)\/8*H<=4*(K-r+w)) ->
  0<= P.localPrice K r w G e c L xT yT z v i b e
end ubf
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfG45512Two
section UnitPackOfFourthMoveCharge47
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure MoveRaw47 (d:ℤ)(kind:TerminalSiteKind)(n:TerminalPointNumbers):Prop where
 low:kind.lowAllowance=0
 three:kind.threeCredit=0
 middle:n.middle=n.leading+2*d
 det:n.determinant=2*n.leading+4*d
 wr:n.wronskianOrder=n.leading+d
 cross:2*n.crossOrder=n.leading+d
 noG:n.secondNumerator=0
lemma MoveRaw47.paid {d:ℤ} {h:TerminalSiteKind} {n:TerminalPointNumbers}(raw:MoveRaw47 d h n)(g:TerminalPointRows h n) :
  n.determinantRoot-2*d=n.leading /\
  2*n.terminalDenominator+n.finalSource-d=n.leading /\
  n.secondNumerator-n.firstDirection+d=0/\n.finalSource=0:=by
 obtain ⟨_,_,a,b,c,e,f⟩:=raw;have o:=g.first_factor;have p:=g.first_source_simple;have q:=g.second_factor;have r:=g.second_source_simple;have s:=g.wronskian;have t:=g.umD;have v:=g.w_eq;have w:=g.phi_eq;have x:=g.det_eq;have i:=g.polar_eq;have j:=g.polar_triangle;have k:=g.root_triangle;have l:=g.shift_triangle;have m:=g.D_eq;omega
end
section
open Polynomial ubl ubY ucB ubQ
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma up1 {x:L}(a:TerminalSiteAt D x .zero):uem D x=0:=by
 cases a with
 | zero i hx hi =>
  rw[uem,ite_eq_right];intro h;obtain ⟨j,hj,h⟩:=Finset.mem_map.mp h
  have e:j=i:=BinaryIRSProfile.domain.injective
   ((jK).injective (h.trans hx))
  subst j;have hj:=(Finset.mem_filter.mp hj).2;omega
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
structure uuC (i a h u y g G e p m K w r:ℤ):Prop where
 low:i=0\/i=1
 lead:0<= a
 mid : -i<= h
 first : -i<= u
 org:y=0\/y=1
 src:e=0\/e=1
 num:0<= g
 poly:0<= p
 nonneg:0<= m
 factor:a+h=2*u+y
 pay:r=u+2*p
 parity:(r-e)%2=0
 wr:m<=2*(u+2*g)
 det:m<=2*K+2*i
 shift:2*w-r<= max 0 (2*m-(u+2*g))+2*i
 midpay:g-i-G+w-(max 0 (u+2*g-(m+1)/2-h-i)+1)/2<=(u-e)/2+2*p
 origin:i=1 -> y=(if 0< g then 1 else 0)
 zero:G=0 -> i=1 -> e=0
 pos:0< G -> i=1 -> e=1
 cross:0< G -> (p< G -> g=p)/\(G<= p -> G<= g)
 triP:min K (u+g+p-w)<= a+2*G-2*w
 triK:min (a+2*G-2*w) (u+g+p-w)<= K
 triS:min K (a+2*G-2*w)<= u+g+p-w
namespace uuC
variable {i a h u y g G e p m K w r:ℤ}(s:uuC i a h u y g G e p m K w r)
include s
lemma basic (a:0<= G):0<= r /\ -i<= K/\2*w-r-6*i<=4*K:=by
 have g:=s.low;have m0:=s.nonneg;have d:=s.det;have b:=s.shift;have v:=s.wr;have ur:=s.pay;have n:=s.num;have first:=s.first;have p0:=s.poly;have e:=s.src;have c:=s.parity
 have f:0<= r:=by
  rcases eq_or_lt_of_le a with z|l
  .have h:=s.zero z.symm
   omega
  by_cases h:p< G
  .have:=(s.cross l).1 h
   omega
  omega
 omega
lemma atZero (z:G=0) :
  w<= r+i/\(e=1 -> w< r)/\(w<0 -> -w<= K):=by
 subst z;have b:=s.lead;have f:=s.mid;have u0:=s.first;have p0:=s.poly;have c:=s.num;have a:=s.low;have y0:=s.org;have g:=s.src;have o:=s.origin;have d:=s.zero rfl;have m0:=s.nonneg;have h:=s.factor;have ur:=s.pay;have j:=s.parity;have l:=s.midpay;have k:=s.triK;have sh:=s.shift;have wr:=s.wr
 have nn:0<= u:=by
  clear*-b f u0 a y0 g o d h ur j c;rcases a with rfl|rfl
  . omega
  . have:=d rfl;have:=o rfl;split_ifs at * <;> omega
 refine ⟨?_,?_,?_⟩
 .clear*-b f u0 p0 c a y0 g o d m0 h ur j l sh wr nn
  rcases a with rfl|rfl
  . rcases g with rfl|rfl <;> omega
  . have:=d rfl;have:=o rfl;split_ifs at * <;> omega
 .intro he
  clear*-b f u0 p0 c a y0 d m0 h ur j l sh wr nn he;rcases a with rfl|rfl
  . subst he;omega
  . have:=d rfl;omega
 .clear*-b p0 c nn k
  omega
lemma atFar (a:0< G)(b:G<= p):2*G-i<= r/\w<= r:=by
 have h0:=s.basic a.le;have e:=(s.cross a).2 b;have f:=s.low;have c:=s.factor;have g:=s.mid;have d:=s.first;have h:=s.org;have ur:=s.pay;have t:=s.triP;omega
lemma atNear (a:0< G)(b:p< G)(e:K=r-w):3*w<=2*r+3*i:=by
 have c:=(s.cross a).1 b;have ur:=s.pay;have sh:=s.shift;have det:=s.det;have f:=s.nonneg;have d:=s.low;omega
lemma atMain (j:16<= G)(c:p< G)(q:a+2*G-w-r<=0)(rw:r< w) :
  w=2*G+a-r/\w<=2*r+i/\5*w<=4*G+4*r-2*e+5*i+2:=by
 have n:=(s.cross (by omega)).1 c
 have ur:=s.pay;have sh:=s.shift;have wr:=s.wr;have x:=s.triP;have y:=s.triS;have k:=s.lead;have o:=s.low;have l:=s.basic (by omega)
 have he:=s.mid;have t:=s.midpay;have f:=s.parity;have b:w=2*G+a-r:=by omega
 have v:w-i<= m:=by omega
 refine ⟨b,by omega,?_⟩
 have d:4*((max 0 (u+2*g-(m+1)/2-h-i)+1)/2)<=2*r-m+2:=by omega
 omega
end uuC
end
section
lemma t_s47 (d L i B a b u y wr m K w e:ℤ)(g:0<=L)(n:L<=1)(f:0 <= i)(c:i<=1)(o:0<=B)(x:B <= i)(l:4*d+L<=a)(j:2*d+L<=b+i)(q:a+b=2*u+y)(t:y<=1)(wy:u<=wr)(wl:i=1 -> y=1 -> u+2<=wr)(pe:(u-3*d+L-e)%2=0)(e0:0<=e)(p:e<=1)(r:2*d+L<=K+i)(km:m+3*d+L+B<=2*K+2*i)(ka:min (a-1+max L B) (wr+(b+i+max L B)/2)<=2*K+2*i)(s:4*w<=e+max (a+3*i-max L B) (max (4*m+3*i) (2*m+a+2*i-b))) :
  B-3*i<=2*(K-2*d)-(w-d+L):=by
 have wu:a+b+i<=2*wr+1:=by clear*-q t wy wl f c;omega
 have ak:a-4*d+2*L<=4*(K-2*d)+4*i+1:=by
  clear*-l j r ka wu g o c;omega
 have ex:B=1 -> K-2*d= -1 -> a-4*d+e<=1:=by
  intro v k;have ab:=min_le_iff.mp ka;have ac:3*d-1<=u:=by clear*-l j q t g f c;omega
  have aa:a>4*d -> wr<=3*d:=by clear*-ab l j r v k g n f c o x;omega
  by_cases z:a>4*d
  .have uu:u=3*d:=by clear*-z ac aa wy l j q t wl v g n f c;omega
   clear*-z uu l j q t wl aa wy pe v k g n f c e0 p;omega
  clear*-z p;omega
 obtain h|h:=le_total (max (4*m+3*i) (2*m+a+2*i-b)) (a+3*i-max L B)
 .rw[max_eq_left h] at s
  clear*-s ak r c f o x p g n ex;omega
 rw[max_eq_right h] at s;clear*-s ak r km j c f o x p g n;omega
structure uuB (d:ℤ)(kind:TerminalSiteKind)(n:TerminalPointNumbers)(B m:ℤ):Prop where
 low:kind.isNode=kind.lowAllowance
 three:kind.threeCredit=0
 b0:0<=B
 bi:B<=kind.lowAllowance
 one:kind=.one -> B=1
 pos:1<=d
 a:4*d+d%2<=n.leading
 b:2*d+d%2<=n.middle+kind.lowAllowance
 m0:0 <= m
 wr:3*d+d%2<=n.wronskianOrder
 wrm:m+5*d+2*(d%2)<=2*n.wronskianOrder
 det:2*d+d%2<=n.determinantRoot+kind.lowAllowance
 detm:m+3*d+d%2+B<=2*n.determinantRoot+2*kind.lowAllowance
 deta:min (n.leading-1+max (d%2) B) (n.wronskianOrder+(n.middle+kind.lowAllowance+max (d%2) B)/2) <=
  2*n.determinantRoot+2*kind.lowAllowance
 slope:4*(n.secondNumerator-n.firstDirection)<=n.finalSource+
  max (n.leading+3*kind.lowAllowance-max (d%2) B)
   (max (4*m+3*kind.lowAllowance) (2*m+n.leading+2*kind.lowAllowance-n.middle))
 shift:n.shiftedLoss <= max (-d-d%2) (2*m-n.wronskianOrder)+2*kind.lowAllowance
 middle:n.firstNumerator-kind.lowAllowance-n.firstDirection+
  min ((d+1)/2) ((n.middle+kind.lowAllowance+max (2*d) ((m+3*d+2*(d%2)+1)/2)-n.wronskianOrder)/2)
    <= n.crossOrder
namespace uuB
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}(raw:uuB d kind n B m)(pr:TerminalPointRows kind n)
include raw pr
lemma so (c:ℤ)(f:c<=kind.lowAllowance)(g:kind=.zero -> c=0) :
  4*kind.threeCredit-3*kind.lowAllowance+c <=
  2*(n.determinantRoot-2*d)-(n.secondNumerator-n.firstDirection-d+d%2):=by
 have bi:=raw.bi;have b0:=raw.b0;have i:=raw.one
 have l:c<=B:=by
  clear*-bi b0 i f g
  cases kind<;>simp[TerminalSiteKind.lowAllowance] at *<;>omega
 have j:0<=kind.lowAllowance:=by cases kind<;>decide
 have k:kind.lowAllowance<=1:=by cases kind<;>decide
 have h:=pr.originY;have low:=raw.low;have o:=pr.wronskian;have oo:=pr.first_numerator_nonneg;have m:=pr.second_factor;have y:=pr.first_source_simple;have e:=pr.second_source_simple
 have s:=t_s47 d (d%2) _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  j k b0 bi raw.a raw.b pr.first_factor (by omega) (by omega) (by
   intro one hy;have z:=h (by omega)
   split_ifs at z<;>omega) (by omega) (by omega) (by omega) raw.det raw.detm raw.deta raw.slope
 rw[raw.three];omega
end uuB
end
namespace uuB
variable {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}(raw:uuB d kind n B m)(pr:TerminalPointRows kind n)
include raw pr
lemma normalize :
  uuC kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial (max 0 (m-d+d%2)) (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2):=by
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr;have f:=pr.second_factor;have e:=pr.first_source_simple;have ff:=pr.first_factor;have a:=raw.a;have b:=raw.b;have low:=raw.low;have v:=raw.three;have ow:=pr.wronskian
 refine ⟨hi,by omega,by omega,by omega,e,pr.second_source_simple,pr.first_numerator_nonneg,
  pr.cross_polynomial_nonneg,le_max_left _ _,by omega,by omega,by omega,?_,?_,?_,?_,
  fun i=>pr.originY (low.trans i),?_,src,?_,?_,?_,?_⟩
 .have x:=raw.wr
  have y:=raw.wrm;omega
 .have x:=raw.det
  have y:=raw.detm;have z:=raw.b0;omega
 .have x:=raw.shift
  have y:=pr.loss;have z:=pr.phi_eq;omega
 .have x:=raw.middle
  have y:=pr.umD;clear*-x y ow f;omega
 .intro z i
  have o:=pr.originY1 (low.trans i);simp[z] at o;exact o
 .intro c
  exact ⟨fun h=>(ukb pr c h).1,fun h=>(unb pr c h).1⟩
 all_goals
  have x:=pr.w_eq;have y:=pr.phi_eq;have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle;clear*-x y z t;omega
  | have t:=pr.root_triangle;clear*-x y z t;omega
  | have t:=pr.shift_triangle;clear*-x y z t;omega
end uuB
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial ubl ubY ucB ubQ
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
def uwW (db dt:ℤ)(a:TerminalSiteKind)(n:TerminalPointNumbers):Prop:=
 (db=0/\dt=0)\/(dt=n.leading/\MoveRaw47 db a n) \/
  (db=0/\∃d B m:ℤ,dt=2*d/\uuB d a n B m)
def uBQ9 (data:A.TerminalData B r)(cut a:K[X]):Prop:=
 ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind ->
  TerminalPointRows kind (data.pointNumbers x m) ->
  uwW (ord x (ext (planeMap cut))) (ord x (ext (planeMap a))) kind (data.pointNumbers x m)
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitPackOfFourthMoveCharge47
